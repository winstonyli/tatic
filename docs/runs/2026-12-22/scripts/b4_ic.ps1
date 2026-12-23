# b4 icount driver: icount.ps1 (6 runs, CPU 4) over exe {old,new} x depth {2e6,8e6,2e7}, two batches (second rotated) so each cell has an A/A repeat. Writes ic-<batch>-<tree>-<d>.txt here.
$Dir = 'C:\Users\Winston Li\AppData\Local\Temp\claude\s\313291975619\scratchpad\b4'
$batches = @{ 1 = 'old','new'; 2 = 'new','old' }
foreach ($bt in 1,2) { foreach ($t in $batches[$bt]) { foreach ($d in 2000000,8000000,20000000) {
  $out = "$Dir\ic-$bt-$t-$d.txt"
  & "$env:USERPROFILE\.claude\samply\icount.ps1" -Exe "$Dir\b4_$t.exe" -Runs 6 -Cpu 4 -ExeArgs "$d" *> $out
  "$bt $t $d done $(Get-Date -Format T)"
}}}
"b4 icount done: 12 cells" | Out-File -Encoding ascii "$env:RUN_DIR\headline.txt"
