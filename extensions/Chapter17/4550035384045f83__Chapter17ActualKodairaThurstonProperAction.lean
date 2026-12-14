import CannasHarness.Chapter17ActualKodairaThurstonSymplecticAction
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Free properly discontinuous action of the actual printed Kodaira–Thurston
subgroup on the original real phase space. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualKodairaThurston

instance actualPrintedGammaAction : MulAction PrintedGamma Phase where
  smul γ z := γ.val z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance actualPrintedGammaContinuous : ContinuousConstSMul PrintedGamma Phase where
  continuous_const_smul γ := (original_gamma_transformation_smooth γ).continuous

@[simp] theorem printedGammaCoordinates_smul (g : Coordinates) (z : Phase) :
    printedGammaCoordinates g • z = affineDeck g z := rfl

theorem actual_gamma_smul_readout (γ : PrintedGamma) (z : Phase) :
    γ • z = affineDeck (printedGammaCoordinates.symm γ) z := by
  have h := congrArg (fun g : PrintedGamma => g • z)
    (printedGammaCoordinates.apply_symm_apply γ)
  exact h.symm.trans (printedGammaCoordinates_smul _ _)

theorem affineDeck_eval_zero (g : Coordinates) (z : Phase) :
    affineDeck g z 0 = z 0 + g.a := rfl
theorem affineDeck_eval_one (g : Coordinates) (z : Phase) :
    affineDeck g z 1 = z 1 + g.b + (g.d : ℝ) * z 3 := rfl
theorem affineDeck_eval_two (g : Coordinates) (z : Phase) :
    affineDeck g z 2 = z 2 + g.d := rfl
theorem affineDeck_eval_three (g : Coordinates) (z : Phase) :
    affineDeck g z 3 = z 3 + g.c := rfl

private theorem int_eq_zero_of_abs_real_lt_one (m : ℤ) (hm : |(m : ℝ)| < 1) : m = 0 :=
  Int.abs_lt_one_iff.mp (by exact_mod_cast hm)

/-- A nontrivial actual deck transformation cannot move a point by less
than one in every coordinate. The y₁ shift disappears before testing the x₂ shear. -/
theorem actual_gamma_eq_one_of_coordinate_displacement_lt_one
    (γ : PrintedGamma) (z : Phase)
    (hn : ∀ i : Fin 4, |(γ • z) i - z i| < 1) : γ = 1 := by
  let g := printedGammaCoordinates.symm γ
  have hr : γ • z = affineDeck g z := actual_gamma_smul_readout γ z
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have h3 := hn 3
  rw [hr,affineDeck_eval_zero,add_sub_cancel_left] at h0
  rw [hr,affineDeck_eval_two,add_sub_cancel_left] at h2
  rw [hr,affineDeck_eval_three,add_sub_cancel_left] at h3
  have hga := int_eq_zero_of_abs_real_lt_one g.a h0
  have hgd := int_eq_zero_of_abs_real_lt_one g.d h2
  have hgc := int_eq_zero_of_abs_real_lt_one g.c h3
  rw [hr,affineDeck_eval_one,hgd,Int.cast_zero,zero_mul,add_zero,add_sub_cancel_left] at h1
  have hgb := int_eq_zero_of_abs_real_lt_one g.b h1
  apply printedGammaCoordinates.symm.injective
  rw [map_one]
  exact Coordinates.ext hga hgb hgc hgd

/-- This is freeness of the original permutation action, not merely faithfulness. -/
theorem actual_gamma_eq_one_of_fixes (γ : PrintedGamma) (z : Phase) (h : γ • z = z) :
    γ = 1 := by
  apply actual_gamma_eq_one_of_coordinate_displacement_lt_one γ z
  intro i
  rw [h,sub_self,abs_zero]
  norm_num

instance actualPrintedGammaFree : IsCancelSMul PrintedGamma Phase :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr actual_gamma_eq_one_of_fixes

private theorem coordinate_abs_sub_le_two {u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) :
    |u-v| ≤ 2*r := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Explicit compact transport estimate in the four printed integer coordinates;
the quadratic part comes from the nontrivial x₂ shear. -/
theorem actual_gamma_coord_bounds (γ : PrintedGamma) (z w : Phase) {r : ℝ}
    (hr : 0 ≤ r) (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) (he : γ • z = w) :
    let g := printedGammaCoordinates.symm γ
    |(g.a : ℝ)| ≤ 2*r ∧ |(g.b : ℝ)| ≤ 2*r + 2*r*r ∧
      |(g.c : ℝ)| ≤ 2*r ∧ |(g.d : ℝ)| ≤ 2*r := by
  let g := printedGammaCoordinates.symm γ
  change |(g.a : ℝ)| ≤ 2*r ∧ |(g.b : ℝ)| ≤ 2*r+2*r*r ∧
    |(g.c : ℝ)| ≤ 2*r ∧ |(g.d : ℝ)| ≤ 2*r
  have h : affineDeck g z = w := (actual_gamma_smul_readout γ z).symm.trans he
  have h0 := congrFun h (0 : Fin 4)
  have h1 := congrFun h (1 : Fin 4)
  have h2 := congrFun h (2 : Fin 4)
  have h3 := congrFun h (3 : Fin 4)
  rw [affineDeck_eval_zero] at h0
  rw [affineDeck_eval_one] at h1
  rw [affineDeck_eval_two] at h2
  rw [affineDeck_eval_three] at h3
  have hdif (i : Fin 4) : |w i-z i| ≤ 2*r :=
    coordinate_abs_sub_le_two
      (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm w i).trans hw)
      (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm z i).trans hz)
  have ha : (g.a : ℝ) = w 0-z 0 := by linarith only [h0]
  have hd : (g.d : ℝ) = w 2-z 2 := by linarith only [h2]
  have hc : (g.c : ℝ) = w 3-z 3 := by linarith only [h3]
  have hb : (g.b : ℝ) = (w 1-z 1) - (g.d : ℝ)*z 3 := by linarith only [h1]
  have hprod : |(g.d : ℝ)*z 3| ≤ 2*r*r := by
    rw [abs_mul]
    exact mul_le_mul (hd ▸ hdif 2)
      (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm z (3 : Fin 4)).trans hz)
      (abs_nonneg _) (by positivity)
  have hb' : |(g.b : ℝ)| ≤ 2*r+2*r*r := by
    rw [hb]
    obtain ⟨hlo,hhi⟩ := abs_le.mp (hdif 1)
    obtain ⟨hpl,hpu⟩ := abs_le.mp hprod
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨ha ▸ hdif 0,hb',hc ▸ hdif 3,hd ▸ hdif 2⟩

/-- All transports of one compact set meeting another are genuinely finite
on the original generated group of permutations. -/
theorem actual_gamma_finite_compact_transports {K L : Set Phase}
    (hK : IsCompact K) (hL : IsCompact L) :
    {γ : PrintedGamma | ((γ • ·) '' K ∩ L).Nonempty}.Finite := by
  obtain ⟨s,hs⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Phase)).mp
    (hK.union hL).isBounded
  let r := max s 0
  have hr : 0 ≤ r := le_max_right _ _
  have bound (x : Phase) (hx : x ∈ K ∪ L) : ‖x‖ ≤ r := by
    have hh : dist x 0 ≤ s := hs hx
    exact (by simpa only [dist_zero_right] using hh : ‖x‖ ≤ s).trans (le_max_left _ _)
  obtain ⟨N,hN⟩ := exists_int_ge (2*r+2*r*r)
  have hN' : 2*r ≤ (N : ℝ) := by
    have hp : 0 ≤ 2*r*r := by positivity
    linarith
  let I : Set ℤ := Icc (-N) N
  let code (γ : PrintedGamma) : ℤ × ℤ × ℤ × ℤ :=
    let g := printedGammaCoordinates.symm γ
    (g.a,g.b,g.c,g.d)
  have ci : Injective code := by
    intro γ η h
    apply printedGammaCoordinates.symm.injective
    exact Coordinates.ext (congrArg Prod.fst h) (congrArg (fun a => a.2.1) h)
      (congrArg (fun a => a.2.2.1) h) (congrArg (fun a => a.2.2.2) h)
  have hI : I.Finite := finite_Icc _ _
  have inside (n : ℤ) (hn : |(n : ℝ)| ≤ (N : ℝ)) : n ∈ I := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hn
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  have hfin : (code ⁻¹' (I ×ˢ (I ×ˢ (I ×ˢ I)))).Finite :=
    (hI.prod (hI.prod (hI.prod hI))).preimage ci.injOn
  refine hfin.subset ?_
  rintro γ ⟨w,⟨⟨z,hz,he⟩,hw⟩⟩
  obtain ⟨ha,hb,hc,hd⟩ := actual_gamma_coord_bounds γ z w hr
    (bound z (Or.inl hz)) (bound w (Or.inr hw)) he
  exact ⟨inside _ (ha.trans hN'),inside _ (hb.trans hN),inside _ (hc.trans hN'),inside _ (hd.trans hN')⟩

instance actualPrintedGammaProperlyDiscontinuous : ProperlyDiscontinuousSMul PrintedGamma Phase where
  finite_disjoint_inter_image := actual_gamma_finite_compact_transports

/-- The quotient is the native orbit quotient of the exact printed group.
No alternate topological model is substituted. -/
abbrev ActualKTQuotient := Quotient (MulAction.orbitRel PrintedGamma Phase)

def ktProjection : Phase → ActualKTQuotient := Quotient.mk (MulAction.orbitRel PrintedGamma Phase)

theorem ktProjection_eq_iff_exists_smul (x y : Phase) :
    ktProjection x = ktProjection y ↔ ∃ γ : PrintedGamma, γ • x = y := by
  constructor
  · intro h
    exact MulAction.mem_orbit_iff.mp (Quotient.exact h.symm)
  · rintro ⟨γ,hγ⟩
    exact (Quotient.sound (show MulAction.orbitRel PrintedGamma Phase y x from
      MulAction.mem_orbit_iff.mpr ⟨γ,hγ⟩)).symm

theorem ktProjection_smul (γ : PrintedGamma) (x : Phase) :
    ktProjection (γ • x) = ktProjection x :=
  ((ktProjection_eq_iff_exists_smul x (γ • x)).2 ⟨γ,rfl⟩).symm

theorem ktProjection_isOpenQuotientMap : IsOpenQuotientMap ktProjection :=
  MulAction.isOpenQuotientMap_quotientMk

theorem actualKTQuotient_t2 : T2Space ActualKTQuotient := inferInstance

theorem actualKTQuotient_secondCountable : SecondCountableTopology ActualKTQuotient :=
  ContinuousConstSMul.secondCountableTopology

#print axioms actual_gamma_eq_one_of_coordinate_displacement_lt_one
#print axioms actual_gamma_eq_one_of_fixes
#print axioms actual_gamma_coord_bounds
#print axioms actual_gamma_finite_compact_transports
#print axioms actualPrintedGammaProperlyDiscontinuous
#print axioms ktProjection_eq_iff_exists_smul
#print axioms actualKTQuotient_t2
#print axioms actualKTQuotient_secondCountable

end CannasHarness.Ch17ActualKodairaThurston
