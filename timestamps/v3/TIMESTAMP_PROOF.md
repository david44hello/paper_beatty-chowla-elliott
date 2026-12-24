# Cryptographic Timestamp Proof — paper_beatty-chowla-elliott (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_beatty-chowla-elliott (v3)`
- **Proof Package Generated:** `2026-12-24 17:18:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `1d616de3976c877521d20f8d76e99811e1096ed5534ab50d58c7b89bea13c69c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 17:18:18 UTC** (signed by DigiCert, serial `0x7679D6CBDB1DDA865D505E0E1FD78872`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 17:18 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `beatty_chowla_elliott_v3.pdf` | 1,057,893 | `24a906640fb1f39382069c1baeb642a55ce65c870f520eb29a528d1a19804b9e` |
| `beatty_chowla_elliott_v3.tex` | 205,917 | `176d8ee83e340cc5f34368b5b52c14c534949fe36fb63d25d311348b03444b97` |
| `beatty_chowla_elliott_v3_source.zip` | 216,765 | `7354192a9e2ab5d4c7ddd25400ea8aac208beca6e476a1a052f43c8b62e0d01a` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `1d616de3976c877521d20f8d76e99811e1096ed5534ab50d58c7b89bea13c69c`) at **`2026-12-24 17:18:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `beatty_chowla_elliott_v3.pdf.tsr` certifies `beatty_chowla_elliott_v3.pdf` (SHA-256 `24a906640fb1f39382069c1baeb642a55ce65c870f520eb29a528d1a19804b9e`) at **`2026-12-24 17:18:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `1d616de3976c877521d20f8d76e99811e1096ed5534ab50d58c7b89bea13c69c`) — **Pending Bitcoin confirmation — submitted 2026-12-24 17:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `beatty_chowla_elliott_v3.pdf.ots` certifies `beatty_chowla_elliott_v3.pdf` (SHA-256 `24a906640fb1f39382069c1baeb642a55ce65c870f520eb29a528d1a19804b9e`) — **Pending Bitcoin confirmation — submitted 2026-12-24 17:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25607740
- **GitHub:** https://github.com/david44hello/paper_beatty-chowla-elliott/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25607740`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_beatty-chowla-elliott/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_beatty-chowla-elliott`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_beatty-chowla-elliott (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `beatty_chowla_elliott_v3.pdf` and `beatty_chowla_elliott_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
