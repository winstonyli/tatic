# a2 icount driver: icount.ps1 (6 runs, CPU 4) per line of a2_ic_cells.txt ("name exe args-with-commas"); raw output ic-<name>.txt here, one summary line per cell to stdout. Usage: a2_ic.ps1 [-List a2_ic_cells.txt]
param([string]$List = 'a2_ic_cells.txt')
$Dir = 'C:\Users\Winston Li\AppData\Local\Temp\claude\s\313291975619\scratchpad\a2'
foreach ($line in Get-Content "$Dir\$List") {
  if (-not $line.Trim()) { continue }
  $name, $exe, $args_ = $line.Trim().Split(' ')
  $out = "$Dir\ic-$name.txt"
  & "$env:USERPROFILE\.claude\samply\icount.ps1" -Exe "$Dir\$exe" -Runs 6 -Cpu 4 -ExeArgs $args_ *> $out
  "$name $exe $args_ done $(Get-Date -Format T): " + ((Get-Content $out | Select-String 'median|best') -join ' ')
}
"a2 icount done: $List" | Out-File -Encoding ascii "$env:RUN_DIR\headline.txt"
