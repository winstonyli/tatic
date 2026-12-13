# ins_row_sites.pl <file.rs>...: prints `<file>:<line>` for each `Ins::Row { .. }` that builds a value rather than being
# a pattern. A pattern is one followed (after its closing brace) by `=>`, `|`, `=` or an `if` guard, preceded by `let`,
# `if let`, `while let` or `@`, or inside a `matches!(` after its first comma. Strings and `//` comments are blanked
# first. Used by ins_row_check.sh, which says what this cannot see.
use strict; use warnings;
for my $f (@ARGV) {
  open my $fh, '<', $f or die "$f: $!\n";
  my $s = do { local $/; <$fh> };
  my $str = qr/"(?:[^"\\]|\\.)*"/; my $cmt = qr{//[^\n]*}; my $chr = qr/'(?:[^'\\]|\\.)'/;
  $s =~ s/($str)|($cmt)|($chr)/ $1 ? '"' . ('x' x (length($1) - 2)) . '"' : $2 ? ' ' x length($2) : "'x'" /gse;
  while ($s =~ /\bIns::Row\s*\{/g) {
    my $start = $-[0];
    my ($i, $depth) = ($+[0], 1);
    while ($i < length($s) && $depth) { my $c = substr($s, $i++, 1); $depth++ if $c eq '{'; $depth-- if $c eq '}'; }
    my $after = substr($s, $i, 40) =~ s/^\s+//r;
    my $before = substr($s, $start > 60 ? $start - 60 : 0, $start > 60 ? 60 : $start);
    next if $after =~ /^(?:=>|\|(?!\|)|=(?![=>])|if\b)/;
    next if $before =~ /(?:\blet|\bif let|\bwhile let|\@)\s*$/;
    my ($d, $in_matches) = (0, 0);
    for (my $j = $start - 1; $j >= 0 && !$in_matches; $j--) {
      my $c = substr($s, $j, 1);
      if ($c =~ /[)\]}]/) { $d++ } elsif ($c =~ /[(\[{]/) {
        if ($d) { $d-- } elsif ($c eq '(' && $j >= 8 && substr($s, $j - 8, 8) eq 'matches!' && substr($s, $j, $start - $j) =~ /,/) { $in_matches = 1 }
      }
    }
    next if $in_matches;
    my $line = 1 + (substr($s, 0, $start) =~ tr/\n//);
    print "$f:$line\n";
  }
}
