#!/usr/bin/perl
# catch_unwind_sites.pl <file>..: for catch_unwind_check.sh. Prints each file whose non-test code names catch_unwind.
# A column-0 `#[cfg(test)]` or `#[test]` item is test code (so a `#[test]` fn under `#[cfg(windows)]` is, and so is a
# `#[cfg(test)] mod tests { }`): it is skipped through its `{..}` body, or through a `;` met outside every bracket
# before any `{`, by the same rule as op_site_count.pl. An indented attribute is not skipped. Brackets are matched on
# a copy with line comments, string and char literals blanked, so a brace in one cannot end an item early. Not blanked:
# a block comment and a raw string, so an unbalanced brace in one inside a test item moves the item's end.
use strict;
use warnings;

for my $file (@ARGV) {
    open(my $fh, '<', $file) or do { warn "$file: $!\n"; next };   # a tracked file missing from the tree: go on
    local $/;
    my $s = <$fh>;
    close $fh;
    $s =~ s/\r//g;
    (my $c = $s) =~ s{(//[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])')}{ (my $b = $1) =~ s/[^\n]/ /g; $b }ge;
    while ($c =~ /^#\[(?:cfg\(test\)|test)\]/mg) {
        my ($start, $i, $depth) = ($-[0], $+[0], 0);
        for (; $i < length $c; $i++) {
            my $ch = substr($c, $i, 1);
            if ($ch eq '{') {
                my $d = 0;
                for (; $i < length $c; $i++) {
                    my $k = substr($c, $i, 1);
                    $d++ if $k =~ /[(\[{]/;
                    if ($k =~ /[)\]}]/) { $d--; if ($d == 0) { $i++; last; } }
                }
                last;
            }
            $depth++ if $ch =~ /[(\[]/;
            $depth-- if $ch =~ /[)\]]/;
            if ($ch eq ';' && $depth == 0) { $i++; last; }
        }
        substr($s, $start, $i - $start) =~ s/[^\n]/ /g;
        pos($c) = $i;
    }
    print "$file\n" if $s =~ /catch_unwind/;
}
