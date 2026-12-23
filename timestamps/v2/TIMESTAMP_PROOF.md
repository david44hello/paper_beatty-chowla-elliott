# Cryptographic Timestamp Proof — paper_beatty-chowla-elliott (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_beatty-chowla-elliott (v2)`
- **Proof Package Generated:** `2026-12-23 10:15:52 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `c24dff0a33d0761a5bbc597412ee85a834ad9e784b163e6863a1b4982c302d72`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 10:15:50 UTC** (signed by DigiCert, serial `0x80DCB10EF6242F60D1EDF59C54E2F921`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 10:15 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `beatty_chowla_elliott_v2_frozen.pdf` | 966,980 | `0016e14398497491155b4a928522cee33c3f474ed883a7050c32faeff29980da` |
| `beatty_chowla_elliott_v2.tex` | 201,975 | `8effd2759f5fe0ec47f7095ec889e4a215785a3f5e19bc9163148a3639826b5e` |
| `beatty_chowla_elliott_v2_source.zip` | 135,717 | `ff40958e3b82175ba44d40b01de1a466d9e0ffffe9773ab973b354f78613ad00` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `c24dff0a33d0761a5bbc597412ee85a834ad9e784b163e6863a1b4982c302d72`) at **`2026-12-23 10:15:50 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `beatty_chowla_elliott_v2_frozen.pdf.tsr` certifies `beatty_chowla_elliott_v2_frozen.pdf` (SHA-256 `0016e14398497491155b4a928522cee33c3f474ed883a7050c32faeff29980da`) at **`2026-12-23 10:15:50 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `c24dff0a33d0761a5bbc597412ee85a834ad9e784b163e6863a1b4982c302d72`) — **Pending Bitcoin confirmation — submitted 2026-12-23 10:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `beatty_chowla_elliott_v2_frozen.pdf.ots` certifies `beatty_chowla_elliott_v2_frozen.pdf` (SHA-256 `0016e14398497491155b4a928522cee33c3f474ed883a7050c32faeff29980da`) — **Pending Bitcoin confirmation — submitted 2026-12-23 10:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25560749
- **GitHub:** https://github.com/david44hello/paper_beatty-chowla-elliott/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25560749`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_beatty-chowla-elliott/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_beatty-chowla-elliott`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_beatty-chowla-elliott (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `beatty_chowla_elliott_v2_frozen.pdf` and `beatty_chowla_elliott_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
