# Cryptographic Timestamp Proof — paper_moreto-character-zeros (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_moreto-character-zeros (v4)`
- **Proof Package Generated:** `2026-12-23 14:25:05 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `54c0a8c53cbd738287b3b5edfc35f15c9abe3e7999e9871f98d375e74e443903`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:25:04 UTC** (signed by DigiCert, serial `0x8D835587BCC508C8C259F50DB3544970`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 14:25 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_moreto_sangroniz_zeros_v4.pdf` | 888,684 | `0fd1095791abfa1f6d6c57b47cfb9fe514b4e77d190d5e4a82fc3a297a982c7f` |
| `Goel_moreto_sangroniz_zeros_v4_source.zip` | 34,478 | `ab519c69a5972442360fa3a8c5a1f18e23fdac1d51957c1d0652077be3af4cd7` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `54c0a8c53cbd738287b3b5edfc35f15c9abe3e7999e9871f98d375e74e443903`) at **`2026-12-23 14:25:04 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_moreto_sangroniz_zeros_v4.pdf.tsr` certifies `Goel_moreto_sangroniz_zeros_v4.pdf` (SHA-256 `0fd1095791abfa1f6d6c57b47cfb9fe514b4e77d190d5e4a82fc3a297a982c7f`) at **`2026-12-23 14:25:04 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `54c0a8c53cbd738287b3b5edfc35f15c9abe3e7999e9871f98d375e74e443903`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_moreto_sangroniz_zeros_v4.pdf.ots` certifies `Goel_moreto_sangroniz_zeros_v4.pdf` (SHA-256 `0fd1095791abfa1f6d6c57b47cfb9fe514b4e77d190d5e4a82fc3a297a982c7f`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25569597
- **GitHub:** https://github.com/david44hello/paper_moreto-character-zeros/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25569597`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_moreto-character-zeros/tree/v4`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_moreto-character-zeros`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_moreto_sangroniz_zeros_v4.pdf` and `Goel_moreto_sangroniz_zeros_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
