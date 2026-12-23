# a1 icount driver: icount.ps1 (6 runs, CPU 4) over a1_t2_rel.exe cells (mode, depth), two batches (second reversed) so each cell has an A/A repeat. Writes ic-<batch>-<mode>-<d>.txt here.
$Dir = 'C:\Users\WINSTO~1\AppData\Local\Temp\claude\s\313291975619\scratchpad\a1'
$cells = @(@('off',500000), @('off',2000000), @('ind',500000), @('ind',2000000), @('ind',20000000))
foreach ($bt in 1,2) {
  $order = if ($bt -eq 1) { $cells } else { $cells[($cells.Count-1)..0] }
  foreach ($c in $order) {
    $m = $c[0]; $d = $c[1]
    $out = "$Dir\ic-$bt-$m-$d.txt"
    & "$env:USERPROFILE\.claude\samply\icount.ps1" -Exe "$Dir\a1_t2_rel.exe" -Runs 6 -Cpu 4 -ExeArgs "$d,$m" *> $out
    "$bt $m $d done $(Get-Date -Format T)"
  }
}
"a1 icount done: 10 cells" | Out-File -Encoding ascii "$env:RUN_DIR\headline.txt"
