# e2 icount driver 2: icount.ps1 (6 runs, CPU 4) per cell "tag depth term" of the list; raw output ic2-<tag>-<term>-<depth>.txt in the scratch dir. Usage: e2_ic2.ps1 -List cells.txt
param([string]$List = 'e2_ic2_cells.txt')
$Dir = 'C:\Users\Winston Li\AppData\Local\Temp\claude\s\313291975619\scratchpad\e2'
foreach ($line in Get-Content "$Dir\$List") {
  if (-not $line.Trim()) { continue }
  $tag, $depth, $term = $line.Trim().Split(' ')
  $out = "$Dir\ic2-$tag-$term-$depth.txt"
  & "$env:USERPROFILE\.claude\samply\icount.ps1" -Exe "$Dir\apply_$tag.exe" -Runs 6 -Cpu 4 -ExeArgs "$depth,$term" *> $out
  "$tag $term $depth done $(Get-Date -Format T): " + ((Get-Content $out | Select-String 'median|best') -join ' ')
}
"e2 icount2 done: $List" | Out-File -Encoding ascii "$env:RUN_DIR\headline.txt"
