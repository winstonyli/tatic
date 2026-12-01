# cite_check.pl <repo root> [doc...]: section cites resolve, in every tracked .md, .rs, .sh and .toml file but the history (docs/superpowers/, docs/runs/, docs/runs.md) and the guards (scripts/check/). A cite is `<long doc>`, "Title" (straight or curly quotes; also: section "Title",
# and a list, "A", "B" and "C", checks each title) where <long doc> is docs/tier-cycle/ or docs/related-work/ (one file per section). The target
# resolves when some line of it (any file under the directory), after stripping heading, list, emphasis and code markers, starts with the title, ending at a word boundary (a title may stop at the
# line's first " (" or ":" part). The same cite to one doc, `docs/<path>.md`, "Title", resolves the same way against that file, and
# fails if the file is missing. Prints each unresolved cite as `<doc>: <target> "<title>"` and a count line; exit 1 if any.
# A number next to docs/related-work/ (`§9`, `section 9`, `sec 9` or bare `9`; either order; `§9 and §12` too) resolves when that directory has a file N-*.md.
# Of a code file only the comments are read, without their markers, so a wrapped cite reads whole.
# Any other mention of either directory fails as "with no section": to point at a long doc as a whole, name its index, <long doc>README.md. A TOUR cite, <long doc>#Title, is tour_check.sh's. An old name of a long doc fails too.
use strict; use warnings; use utf8; use File::Find;
binmode STDOUT, ":encoding(UTF-8)";
my $root = shift or die "usage: cite_check.pl <repo root> [doc...]\n";
chdir $root or die "$root: $!\n";
my @targets = qw(docs/tier-cycle/ docs/related-work/);
my %files; for my $d (@targets) { find(sub { push @{ $files{$d} }, $File::Find::name if -f && /.md$/ && $_ ne "README.md" }, $d) if -d $d }
my @docs = @ARGV ? @ARGV : split /\n/, `git ls-files "*.md" "*.rs" "*.sh" "*.toml" ":!docs/superpowers" ":!docs/runs" ":!docs/runs.md" ":!scripts/check"`;
my %comment = (rs => qr{//[/!]?}, sh => qr{#}, toml => qr{#});
sub norm { my $s = shift; $s =~ s/\s+/ /g; $s =~ s/^ //; $s =~ s/ $//; $s }
# the lines of one doc a title can start, without heading, list and emphasis markers; undef when it does not exist
my %lines;
sub lines_of {
  my $f = shift;
  return $lines{$f} if exists $lines{$f};
  open my $fh, "<:encoding(UTF-8)", $f or return $lines{$f} = undef;
  local $/ = "\n"; # a caller may be slurping with $/ undef
  my @l; while (my $l = <$fh>) { chomp $l; $l =~ s/^\s*(?:#+\s*|[-*]\s+|\*+|_|`)+//; $l = norm($l); push @l, $l if length $l }
  $lines{$f} = \@l;
}
my %anchors = map { my $f = $_; ($f => [map { @{ lines_of($_) || [] } } sort @{ $files{$f} || [] }]) } @targets;
my ($n, $bad) = (0, 0);
my $alt = join '|', map { quotemeta } @targets;
my $q = qr{["“][^"”]{3,200}["”]};
my $titles = qr{$q(?:(?:,\s*|,?\s+and\s+)$q)*};
# counts and checks each quoted title of `$list` against `$anchors` (undef: the cited file is missing)
sub check {
  my ($doc, $f, $list, $anchors) = @_;
  for my $title (map { norm($_) } $list =~ /["“]([^"”]+)["”]/g) {
    $n++;
    (my $s = $title) =~ s/[.,;:]+$//; $s =~ s/^`+//; # lines lose their leading code marker too
    my $ok = $anchors && grep { /^\Q$s\E(?!\w)/ } @$anchors;
    unless ($ok) { $bad++; print "$doc: $f \"$title\"" . ($anchors ? "" : " (no such file)") . "\n" }
  }
}
for my $doc (@docs) {
  open my $fh, '<:encoding(UTF-8)', $doc or next;
  local $/; my $t = <$fh>;
  my ($ext) = $doc =~ /\.(\w+)$/;
  if (my $c = $comment{$ext // ""}) { $t = join "", map { /$c(.*)/ ? "$1\n" : "" } split /^/, $t }
  while ($t =~ /(docs\/tier-cycle\.md|RELATED_WORK\.md|TYPES\.md)/g) { $bad++; print "$doc: $1 is an old name\n" }
  while ($t =~ s/($alt)`?,?\s+\(?(?:sections?\s+)?($titles)//) { check($doc, $1, $2, $anchors{$1} || []) }
  while ($t =~ s{(?<![\w/.-])(docs/[\w./-]+\.md)`?,?\s+\(?(?:sections?\s+)?($titles)}{}) { check($doc, $1, $2, lines_of($1)) }
  my $rw = qr{docs/related-work/};
  my $sec = qr{(?:§|sections?\s+|sec\s+)};
  my $list = qr{$sec?\d+\b(?:(?:,\s+|\s+and\s+|\s+to\s+|-)$sec?\d+\b)*};
  while ($t =~ s/(?:$rw`?,?\s+($list)|($list)\s+of\s+`?$rw)//) {
    for my $s (($1 // $2) =~ /\d+/g) {
      $n++;
      next if grep { m{/0*$s-[^/]*$} } @{ $files{"docs/related-work/"} || [] };
      $bad++; print "$doc: docs/related-work/ §$s\n";
    }
  }
  while ($t =~ /([^\n]{0,60})($alt)(?!README\.md|#)([^\n]{0,30})/g) { $bad++; print "$doc: $2 with no section: $1$2$3\n" }
}
print "$n section cites checked, $bad unresolved\n";
exit($bad ? 1 : 0);
