# Cryptographic Timestamp Proof — paper_beatty-chowla-elliott (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_beatty-chowla-elliott (v4)`
- **Proof Package Generated:** `2026-12-26 23:40:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `db87785caef47f488c264cffd39383b1a2906e70d577355ad8517ef8f31f4f6c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 23:40:25 UTC** (signed by DigiCert, serial `0xBEA0BA21EDE95EDEB70E8381222FDDCF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 23:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `beatty_chowla_elliott_v4.pdf` | 1,058,820 | `a8dbfd1dd3a217f829da2453fae82a6ffcfcf2df722244c6bfa78b1889e83d7f` |
| `beatty_chowla_elliott_v4.tex` | 206,210 | `91795d48497513d626155c149d590d0bf6d14044672fc3b54824b9eedea17810` |
| `beatty_chowla_elliott_v4_source.zip` | 216,811 | `dba78196cf2400dbdd6e5f86de73856bf96b2abab39a9f0ec941e20d419d8037` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `db87785caef47f488c264cffd39383b1a2906e70d577355ad8517ef8f31f4f6c`) at **`2026-12-26 23:40:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `beatty_chowla_elliott_v4.pdf.tsr` certifies `beatty_chowla_elliott_v4.pdf` (SHA-256 `a8dbfd1dd3a217f829da2453fae82a6ffcfcf2df722244c6bfa78b1889e83d7f`) at **`2026-12-26 23:40:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `db87785caef47f488c264cffd39383b1a2906e70d577355ad8517ef8f31f4f6c`) — **Pending Bitcoin confirmation — submitted 2026-12-26 23:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `beatty_chowla_elliott_v4.pdf.ots` certifies `beatty_chowla_elliott_v4.pdf` (SHA-256 `a8dbfd1dd3a217f829da2453fae82a6ffcfcf2df722244c6bfa78b1889e83d7f`) — **Pending Bitcoin confirmation — submitted 2026-12-26 23:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25670540
- **GitHub:** https://github.com/david44hello/paper_beatty-chowla-elliott/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25670540`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_beatty-chowla-elliott/tree/v4`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_beatty-chowla-elliott`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `beatty_chowla_elliott_v4.pdf` and `beatty_chowla_elliott_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
