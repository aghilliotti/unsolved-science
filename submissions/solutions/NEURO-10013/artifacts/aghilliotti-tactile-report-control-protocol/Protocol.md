# NEURO-10013.M1 · Tactile percept protocol

## Scope and registration

This is a prospective analysis plan for a new analysis of already-public data. Freeze
this protocol and its scoring code in a public Git commit before examining EEG,
labels, or any outputs from this analysis. Use that commit's permanent URL as the
registration identifier and report every departure from it. The original paper and
archive metadata informed the design. This is a secondary-data registration and
includes no claim of fresh or blinded data collection.

The assay asks whether a pre-response neural score distinguishes reports of feeling
a near-threshold vibration from reports of missing a physically matched vibration.
Inference is limited to report-associated evidence in the studied human population.
The score can reflect access, attention, preparatory processes or awareness. A
negative assay is inconclusive about experience. Catch trials are controls for the
target vibration and may include other experiences.

## Locked data and sample

Use OpenNeuro ds001785 version 1.1.1, dataset snapshot commit
`53be0167e7068aba693d57923eb4c9c037878159`, with both adaptive-task event TSVs and
their corresponding continuous EEGLAB scalp EEG recordings. Include all healthy
scalp EEG participants present in the snapshot. Exclude intracranial, threshold
calibration and derivative data. The dataset was obtained from the Open Neuro database.

The task delivers a 100 ms stimulus during a 2 s window or omits it on catch trials.
Participants first report detection 1 s after the window ends, then report confidence.
Use the documented SDT labels hit, miss, and cr (correct rejection). False alarms
stay in the flow counts and are excluded from the locked contrasts. Retain confidence
on its original 0–100 scale. Keep a participant-by-reason table of all exclusions.

- Source data and codebook: [OpenNeuro v1.1.1](https://doi.org/10.18112/openneuro.ds001785.v1.1.1).
- Study design: [Pereira et al., *Nature Communications* 12, 3261 (2021)](https://doi.org/10.1038/s41467-021-23540-y).

## EEG extraction

Use the adult adaptive-task `.set` with its `.fdt` sidecar and its BIDS `events.tsv`.
Read with MNE 1.9.0 using `read_raw_eeglab`; retain native timestamps and data in
volts, converted to microvolts for amplitude rules. Keep each TSV's original event
order. Use the rows denoting adaptive task trials with an SDT label and the documented
trial onset. If trial onset or timing origin is ambiguous, declare extraction
inconclusive and report the metadata discrepancy before any outcome analysis.

For stimulus-present trials let t = trial onset + `stimon`, in seconds. Retain entries
with `0.25 <= stimon < 1.75`. Align to the nearest EEG sample. Before comparing
reports, verify on each recording that the recorded actuator audio is consistent
with this alignment. Exclude a recording if stimulus-present epochs lack a usable
actuator trace or the median absolute latency discrepancy exceeds 50 ms. Detect the
actuator onset by the first 10 ms rolling RMS in the documented audio channel within
±100 ms of t exceeding five times the RMS in [t−0.225,t−0.125) s.
For catch trials there is no physical t. Use a fixed pseudo-latency
`0.25 + 1.5 * ((73 * trial_index) % 151) / 151` seconds after trial onset. Count the
first trial as index 1 within a recording, prior to exclusions.

Use the native EEG reference and no noncausal filter. For FCz, Cz, and CPz, reject
the epoch if any sample in [t−0.25,t+0.50) s is unavailable or nonfinite or if the
peak-to-peak amplitude exceeds 150 µV on any of those three channels. Apply the
same exclusion rules to all three contrasts. Half-open windows use sample timestamps
relative to the aligned t. Take the unweighted mean across samples and across the
three channels in each of these windows:

| CSV score | Window | Score |
| --- | --- | --- |
| `late` | [0.25, 0.50) s | Window mean minus the prestimulus baseline mean |
| `early` | [0.05, 0.20) s | Absolute window mean minus baseline, i.e. absolute value of their difference |
| `pre` | [−0.15, −0.05) s | Window mean minus the prestimulus baseline mean |

Baseline is [−0.25, −0.15) s. Features never extend into the response interval.
Export one eligible trial per row to a CSV with columns
`subject,run,trial,sdt,amp,latency,confidence,late,early,pre`.
Use the original 1-based trial index, the numeric amplitude from the BIDS event,
the physical or pseudo-latency in seconds and the EEG scores in µV. Use 0 for
catch amplitude. Exclude trials with missing confidence and report how many.
A sample extractor must save the snapshot and file checksums and the stage-wise
flow counts. The supplied checker starts from this CSV interface.

## Pairing and controls

Within subject and run, stratify by consecutive 50-trial blocks and 0.25 s latency
bins starting at 0.25 s. Form pairs without reuse, sorted by original trial indices
within strata, then zipped in order. In the primary and temporal-control analyses,
include exact recorded amplitude in the stratum and pair hit to miss. Use the same
pairs for both scores. For the positive control, pair hits with confidence ≥75 to
correct rejections with confidence ≥75, using the same strata apart from
amplitude. This control measures stimulus-linked neural discrimination under
clear report conditions. It is expected to reflect physical stimulation and serves
solely as an instrument check.

Within participant each contrast yields the fraction of pairs where the first
trial's score exceeds the second's, giving ties half weight. The participant is
the unit of inference. Retain only participants with ≥10 pairs in both sets.
If fewer than 10 qualify, conclude insufficient support and report all counts.

- **Positive control**. Median participant early-score pair fraction exceeds 0.55.
- **Negative control**. Median participant prestimulus-score pair fraction is
  equivalent to chance within (0.40,0.60). Use two one-sided sign tests, each at
  0.05. A wide interval with insufficient precision is inconclusive.
- **Primary result**. Median participant late-score pair fraction exceeds 0.55.
  The control and primary directional comparisons use one-sided exact sign
  tests at 0.05. Boundary ties count against a pass. The operational result
  requires all four tests to pass, so significance is assessed for the
  conjunction. Report every p value and per-participant pair fraction even if a
  control fails. There is no fallback classifier or threshold tuning.

A failure of either control suspends the report-associated interpretation. If
both controls pass and the main criterion fails, report that the locked assay
did not establish the predicted association. Equal amplitude matching does
not equalize all latent attention or stimulus-history effects. No-report,
cross-species and individual diagnoses require separate validation.

## Reproduce the scoring

```bash
python3 score_protocol.py --self-test
python3 score_protocol.py eligible_trials.csv
```

The first command exercises the primary contrast, both controls and the minimum
sample rule using generated data. The second is reserved for a later secondary
analysis under the public registration. No empirical results are included here.
