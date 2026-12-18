# Configure the Windows CI runner environment before restoring caches and building:
# 1. Place `ELAN_HOME` on the runner's local SSD (`$RUNNER_TEMP\elan`) instead of
#    `C:\Users\runneradmin\.elan`.
# 2. Discover a Python 3.11+ interpreter (with stdlib `tomllib`) once and export
#    `PYTHON_BIN` so subsequent bash steps avoid probing WindowsApps alias stubs.
# 3. Exclude the workspace, temp/elan directory, and build toolchain processes
#    from Windows Defender real-time scanning when Defender cmdlets are available.

$elanHome = Join-Path $env:RUNNER_TEMP "elan"
[System.IO.File]::AppendAllText($env:GITHUB_ENV, "ELAN_HOME=$elanHome`n")

$py = $null
foreach ($cand in @("python", "python3")) {
  foreach ($cmd in (Get-Command $cand -All -ErrorAction SilentlyContinue)) {
    if ($cmd.CommandType -ne "Application") { continue }
    try {
      & $cmd.Source -c "import tomllib" 2>$null
      if ($LASTEXITCODE -eq 0) {
        $py = $cmd.Source
        break
      }
    } catch {}
  }
  if ($py) { break }
}
if (-not $py) {
  Write-Error "Python 3.11+ (with stdlib tomllib) is required."
  exit 1
}
[System.IO.File]::AppendAllText($env:GITHUB_ENV, "PYTHON_BIN=$py`n")
Write-Host "Configured ELAN_HOME=$elanHome"
Write-Host "Configured PYTHON_BIN=$py"

if ($env:GITHUB_ACTIONS -eq 'true' -and (Get-Command Add-MpPreference -ErrorAction SilentlyContinue)) {
  try {
    $paths = @($env:GITHUB_WORKSPACE, $env:RUNNER_TEMP) | Where-Object { $_ }
    if ($paths.Count -gt 0) {
      Add-MpPreference -ExclusionPath $paths -ErrorAction SilentlyContinue
    }
    Add-MpPreference -ExclusionProcess "lean.exe", "lake.exe", "clang.exe", "ld.lld.exe", "lld.exe", "tar.exe", "zstd.exe", "git.exe", "python.exe" -ErrorAction SilentlyContinue
  } catch {
    Write-Host "Defender exclusion skipped: $_"
  }
}
