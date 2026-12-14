import CannasHarness.Chapter11HoferNativeEndNormalizedCutoffs

/-! The genuine Hofer integrals indexed by the full and normalized
cutoff classes have equal suprema, on any measurable restriction of
the source, for actual C¹ jets. Pointwise eventually exact matching of
both cutoff coefficients uses no global bound on the height. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18400000
set_option synthInstance.maxHeartbeats 1080000
noncomputable section
open Set Filter Manifold MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,P)

def nativeEndNormalizedFirstOrderHoferEnergy
    (α : Form E M 1) (u : P→M) (a : P→ℝ) (U : Set P) : ℝ≥0∞ :=
  ⨆ c : EndNormalizedHoferCutoff,∫⁻ z in U,ENNReal.ofReal (nativeBubbleCutoffJet α u a c.1 z) ∂volume

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_end_normalized_hofer_cutoff_jet_eventually_eq
    (α : Form E M 1) (u : P→M) (a : P→ℝ) (c : AdmissibleHoferCutoff) (z : P) :
    (fun n : ℕ=>nativeBubbleCutoffJet α u a
      (endNormalizedHoferCutoffMatching c n (Nat.cast_nonneg n)).1 z)=ᶠ[atTop]
        (fun _=>nativeBubbleCutoffJet α u a c z) := by
  obtain ⟨N,hN⟩ := exists_nat_gt |a z|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hy : |a z|<(n:ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hz := native_end_normalized_cutoff_matches_original_germ c (n:ℝ)
    (Nat.cast_nonneg n) (abs_lt.mp hy)
  unfold nativeBubbleCutoffJet
  rw [hz.deriv_eq,hz.eq_of_nhds]

theorem native_first_order_hofer_energy_eq_end_normalized_of_C1
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (a : P→ℝ) (U : Set P)
    (hu : ContMDiff IP IE 1 u) (ha : ContDiff ℝ 1 a) :
    nativeFirstOrderHoferEnergy α u a U=nativeEndNormalizedFirstOrderHoferEnergy α u a U := by
  let F : AdmissibleHoferCutoff→P→ℝ≥0∞ := fun c z=>ENNReal.ofReal (nativeBubbleCutoffJet α u a c z)
  let bound := nativeEndNormalizedFirstOrderHoferEnergy α u a U
  have hMeas (c : AdmissibleHoferCutoff) : Measurable (F c) :=
    (ENNReal.continuous_ofReal.comp (native_first_order_hofer_cutoff_continuous_of_C1 α hα u a hu ha c)).measurable
  have hLe (d : EndNormalizedHoferCutoff) : (∫⁻ z in U,F d.1 z ∂volume)≤bound :=
    le_iSup (fun d : EndNormalizedHoferCutoff=>∫⁻ z in U,F d.1 z ∂volume) d
  apply le_antisymm
  · apply iSup_le
    intro c
    let C : ℕ→EndNormalizedHoferCutoff := fun n=>endNormalizedHoferCutoffMatching c n (Nat.cast_nonneg n)
    have hT (z : P) : Tendsto (fun n=>F (C n).1 z) atTop (𝓝 (F c z)) := by
      apply tendsto_const_nhds.congr'
      exact ((native_end_normalized_hofer_cutoff_jet_eventually_eq α u a c z).fun_comp ENNReal.ofReal).symm
    change (∫⁻ z in U,F c z ∂volume)≤bound
    calc
      _=∫⁻ z in U,liminf (fun n=>F (C n).1 z) atTop ∂volume :=
        lintegral_congr (fun z=>(hT z).liminf_eq.symm)
      _≤liminf (fun n=>∫⁻ z in U,F (C n).1 z ∂volume) atTop :=
        lintegral_liminf_le (fun n=>hMeas (C n).1)
      _≤bound := (liminf_le_liminf (Eventually.of_forall (fun n=>hLe (C n)))).trans_eq (liminf_const bound)
  · apply iSup_le
    intro c
    exact le_iSup (fun d : AdmissibleHoferCutoff=>∫⁻ z in U,F d z ∂volume) c.1

#print axioms native_end_normalized_hofer_cutoff_jet_eventually_eq
#print axioms native_first_order_hofer_energy_eq_end_normalized_of_C1
end CannasHarness.Smooth.Ch11HoferNativeBubble
