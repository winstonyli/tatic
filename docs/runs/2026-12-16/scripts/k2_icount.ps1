# k2: retired instructions of the probe tree's four counting tests (one arm each, with and without calls), 3 runs
# each on CPU 4. Usage: k2_icount.ps1 <test exe>; the exe is copied into $env:RUN_DIR as k2probe.exe first.
param([Parameter(Mandatory)][string]$Exe)
$ErrorActionPreference = 'Stop'
$copy = Join-Path $env:RUN_DIR 'k2probe.exe'
Copy-Item -LiteralPath $Exe -Destination $copy
foreach ($t in 'k_count_off_base', 'k_count_off_calls', 'k_count_on_base', 'k_count_on_calls') {
    "== $t"
    & "$env:USERPROFILE\.claude\samply\icount.ps1" -Exe $copy -Runs 3 -Cpu 4 -ExeArgs "--ignored,--exact,gate::tests::t3_gen::$t,--test-threads,1"
}
Remove-Item -LiteralPath $copy
