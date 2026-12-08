#!/usr/bin/perl
# op_site_count.pl <names> <file>..: for op_site_check.sh. <names> is the operator constants joined by `|`. Prints
# `site <count> <file>` for a file whose non-test code names an operator in a `Node::Op(<names>, ..)` pattern, a
# `matches!(<expr>, <pattern>)` test or a `[<names>].contains(&` list (each name once per source position), and
# `numeric <file>:<line>` for `OP_INFO[<digit>`, `Node::Op(<digit>`, `Node::Op(<ident> @ <digit>` and `op(<digit>`
# (`Term::op` or a local `op`), test items included.
use strict;
use warnings;

my $names = shift @ARGV;
my $name = qr/\b(?:$names)\b/;

# The index just past the bracket that closes the one at $open (`(`, `[` or `{` alike), or the text's end.
sub close_of {
    my ($s, $open) = @_;
    my $depth = 0;
    for (my $i = $open; $i < length $$s; $i++) {
        my $c = substr($$s, $i, 1);
        $depth++ if $c =~ /[(\[{]/;
        if ($c =~ /[)\]}]/) { $depth--; return $i + 1 if $depth == 0; }
    }
    return length $$s;
}

for my $file (@ARGV) {
    open(my $fh, '<', $file) or die "$file: $!";
    local $/;
    my $s = <$fh>;
    close $fh;
    $s =~ s/\r//g;
    # line comments, plain string and char literals hold no code: blank them, keeping every newline and offset (block
    # comments and raw strings are not blanked: church-bv's non-test code has none)
    $s =~ s{(//[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])')}{ (my $b = $1) =~ s/[^\n]/ /g; $b }ge;
    # a numeric operator id fails in test code too, so it is looked for before the test items are blanked
    while ($s =~ /OP_INFO\[\s*\d|Node::Op\(\s*(?:\w+\s*@\s*\(?\s*)?\d|\bop\(\s*\d/g) {
        my $line = 1 + (substr($s, 0, $-[0]) =~ tr/\n//);
        print "numeric $file:$line\n";
    }
    # a column-0 `#[cfg(test)]` or `#[test]` item is test code: blank it through its `{..}` body, or through a `;` met
    # outside every bracket before any `{`. An indented attribute is left alone (it would end at its impl's `}`).
    while ($s =~ /^#\[(?:cfg\(test\)|test)\]/mg) {
        my ($start, $i, $depth) = ($-[0], $+[0], 0);
        for (; $i < length $s; $i++) {
            my $c = substr($s, $i, 1);
            if ($c eq '{') { $i = close_of(\$s, $i); last; }
            $depth++ if $c =~ /[(\[]/;
            $depth-- if $c =~ /[)\]]/;
            if ($c eq ';' && $depth == 0) { $i++; last; }
        }
        (my $blank = substr($s, $start, $i - $start)) =~ s/[^\n]/ /g;
        substr($s, $start, $i - $start) = $blank;
        pos($s) = $i;
    }
    my %at;
    my $mark = sub { # every operator name in [$from, $to)
        my ($from, $to) = @_;
        my $part = substr($s, $from, $to - $from);
        $at{$from + $-[0]} = 1 while $part =~ /$name/g;
    };
    while ($s =~ /Node::Op\(/g) { # the first argument: up to the first `,` outside nested brackets
        my ($from, $i, $depth) = (pos($s), pos($s), 0);
        for (; $i < length $s; $i++) {
            my $c = substr($s, $i, 1);
            $depth++ if $c =~ /[(\[]/;
            last if $c =~ /[)\]]/ && $depth-- == 0;
            last if $c eq ',' && $depth == 0;
        }
        $mark->($from, $i);
    }
    while ($s =~ /matches!\(/g) { # the pattern: after the first `,` outside nested brackets
        my $open = pos($s) - 1;
        my ($end, $i, $depth) = (close_of(\$s, $open), $open + 1, 0);
        for (; $i < $end; $i++) {
            my $c = substr($s, $i, 1);
            $depth++ if $c =~ /[(\[{]/;
            $depth-- if $c =~ /[)\]}]/;
            last if $c eq ',' && $depth == 0;
        }
        $mark->($i, $end);
    }
    $mark->($-[1], $+[1]) while $s =~ /\[([^\[\]]*)\]\s*\.contains\(&/g;
    my $count = keys %at;
    print "site $count $file\n" if $count;
}
