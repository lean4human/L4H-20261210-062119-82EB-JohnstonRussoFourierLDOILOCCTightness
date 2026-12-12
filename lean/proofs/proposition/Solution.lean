-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.Measurement.FourierLDOILOCCRefutation

open scoped BigOperators
open D5.S3.Quantum.Measurement.FourierLDOILOCCRefutation

-- Convert the two copies of the protocol carrier while preserving each instrument.
private def toUpstream {n : ℕ} : FourierLDOIProtocol n → Protocol n
  | .leaf g => .leaf g
  | .alice K hK next => .alice K hK (fun a => toUpstream (next a))
  | .bob K hK next => .bob K hK (fun a => toUpstream (next a))

private def fromUpstream {n : ℕ} : Protocol n → FourierLDOIProtocol n
  | .leaf g => .leaf g
  | .alice K hK next => .alice K hK (fun a => fromUpstream (next a))
  | .bob K hK next => .bob K hK (fun a => fromUpstream (next a))

private theorem toUpstream_score {n : ℕ} (l : Fin n × Fin n)
    (T : FourierLDOIProtocol n) (v : Fin n × Fin n → ℂ) :
    score l (toUpstream T) v = fourierLDOIScore l T v := by
  induction T generalizing v with
  | leaf g => simp only [toUpstream, score, fourierLDOIScore, mass, fourierLDOIMass]
  | alice K hK next ih =>
      simp only [toUpstream, score, fourierLDOIScore]
      refine Finset.sum_congr rfl ?_
      intro a _
      exact ih a (actA (K a) v)
  | bob K hK next ih =>
      simp only [toUpstream, score, fourierLDOIScore]
      refine Finset.sum_congr rfl ?_
      intro a _
      exact ih a (actB (K a) v)

private theorem fromUpstream_score {n : ℕ} (l : Fin n × Fin n)
    (T : Protocol n) (v : Fin n × Fin n → ℂ) :
    fourierLDOIScore l (fromUpstream T) v = score l T v := by
  induction T generalizing v with
  | leaf g => simp only [fromUpstream, score, fourierLDOIScore, mass, fourierLDOIMass]
  | alice K hK next ih =>
      simp only [fromUpstream, score, fourierLDOIScore]
      refine Finset.sum_congr rfl ?_
      intro a _
      exact ih a (actA (K a) v)
  | bob K hK next ih =>
      simp only [fromUpstream, score, fourierLDOIScore]
      refine Finset.sum_congr rfl ?_
      intro a _
      exact ih a (actB (K a) v)

private theorem toUpstream_success (n : ℕ) (T : FourierLDOIProtocol n) :
    success n (toUpstream T) = fourierLDOISuccess n T := by
  unfold success fourierLDOISuccess
  apply congrArg (fun s : ℝ => (1 / (n : ℝ)^2) * s)
  apply Finset.sum_congr rfl
  intro l _
  exact toUpstream_score l T (fourierLDOIState l)

private theorem fromUpstream_success (n : ℕ) (T : Protocol n) :
    fourierLDOISuccess n (fromUpstream T) = success n T := by
  unfold success fourierLDOISuccess
  apply congrArg (fun s : ℝ => (1 / (n : ℝ)^2) * s)
  apply Finset.sum_congr rfl
  intro l _
  exact fromUpstream_score l T (phi l)

private theorem fourierLDOISuccess_range (n : ℕ) :
    Set.range (fourierLDOISuccess n) = Set.range (success n) := by
  ext x
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨toUpstream T, toUpstream_success n T⟩
  · rintro ⟨T, rfl⟩
    exact ⟨fromUpstream T, fromUpstream_success n T⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Quantum.Measurement.FourierLDOILOCCRefutation.result
  intro n hn
  unfold optLOCC
  rw [← fourierLDOISuccess_range n]
  exact h n hn
