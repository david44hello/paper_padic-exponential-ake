# Cryptographic Timestamp Proof — paper_padic-exponential-ake (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_padic-exponential-ake (v3)`
- **Proof Package Generated:** `2026-12-23 10:15:33 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `c431c07f62aa79eb00e8f43256ffe5992ac01f87f31ebab5784afdc4c939b9ed`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 10:15:31 UTC** (signed by DigiCert, serial `0xB90965F846B077EACC4A1A5942125B10`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 10:15 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `padic_exponential_ake_v3_frozen.pdf` | 922,961 | `db7c1a21a009dca2fc7f274e1e7605e5b1c024961ae2ad7f0283767c9992115d` |
| `padic_exponential_ake_v3.tex` | 181,896 | `ad469c1d5bae106cf2418f719456aea55507e1bd16befe3e42b55e412bad5680` |
| `padic_exponential_ake_v3_source.zip` | 52,202 | `146f84058359c777406d07076b036e75d31dc3953510b7b84a64c279aab18cf6` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `c431c07f62aa79eb00e8f43256ffe5992ac01f87f31ebab5784afdc4c939b9ed`) at **`2026-12-23 10:15:31 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `padic_exponential_ake_v3_frozen.pdf.tsr` certifies `padic_exponential_ake_v3_frozen.pdf` (SHA-256 `db7c1a21a009dca2fc7f274e1e7605e5b1c024961ae2ad7f0283767c9992115d`) at **`2026-12-23 10:15:31 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `c431c07f62aa79eb00e8f43256ffe5992ac01f87f31ebab5784afdc4c939b9ed`) — **Pending Bitcoin confirmation — submitted 2026-12-23 10:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `padic_exponential_ake_v3_frozen.pdf.ots` certifies `padic_exponential_ake_v3_frozen.pdf` (SHA-256 `db7c1a21a009dca2fc7f274e1e7605e5b1c024961ae2ad7f0283767c9992115d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 10:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25560747
- **GitHub:** https://github.com/david44hello/paper_padic-exponential-ake/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25560747`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_padic-exponential-ake/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_padic-exponential-ake`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_padic-exponential-ake (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `padic_exponential_ake_v3_frozen.pdf` and `padic_exponential_ake_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
