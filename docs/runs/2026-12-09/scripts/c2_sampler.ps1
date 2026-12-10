# c2_sampler.ps1 <out tsv> <stop file>: every 250 ms, commit / working set / threads of each A.exe and B.exe process,
# until the stop file exists (deadline 30 min)
param($Out, $Stop)
$t0 = Get-Date
"ms`tname`tpid`tcommit_mb`tws_mb`tthreads" | Out-File -Encoding ascii $Out
while (-not (Test-Path $Stop) -and ((Get-Date) - $t0).TotalMinutes -lt 30) {
  $ms = [int]((Get-Date) - $t0).TotalMilliseconds
  Get-Process -Name A, B -ErrorAction SilentlyContinue | ForEach-Object {
    "$ms`t$($_.ProcessName)`t$($_.Id)`t$([int]($_.PagedMemorySize64/1MB))`t$([int]($_.WorkingSet64/1MB))`t$($_.Threads.Count)" } | Out-File -Encoding ascii -Append $Out
  Start-Sleep -Milliseconds 250
}
