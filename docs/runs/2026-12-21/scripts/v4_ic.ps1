# Runs icount.ps1 over exe x mode x term x N; writes one result file per cell. Usage: ic.ps1 <exe> <tag>
param([string]$Exe, [string]$Tag)
$S = Split-Path $MyInvocation.MyCommand.Path
foreach ($m in 'big','small') { foreach ($t in 'inc','fact') { foreach ($n in 1000000,5000000) {
  $out = "$S\ic-$Tag-$m-$t-$n.txt"
  & "$env:USERPROFILE\.claude\samply\icount.ps1" -Exe $Exe -Runs 6 -Cpu 4 -ExeArgs "$m,$t,$n" *> $out
  "$Tag $m $t $n done"
}}}
