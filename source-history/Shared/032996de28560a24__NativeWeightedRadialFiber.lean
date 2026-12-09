import CannasHarness.NativeWeightedRadialGerm
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
open Set

namespace CannasHarness.NativeWeightedRadialFiber
open CannasHarness.NativeWeightedRadialGerm

variable {I J V : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def radialSlice (u : I → V) (w : J → V) (ε : ℝ) (y : V) :
    Set ((I → ℝ) × (J → ℂ)) :=
  {p | (∀ i, |p.1 i| < ε) ∧ (∀ j, Complex.normSq (p.2 j) < ε) ∧
    radialMoment u w p.1 p.2 = y}

def coeffProjection (p : (I → ℝ) × (J → ℂ)) : (I → ℝ) × (J → ℝ) :=
  (p.1, fun j => Complex.normSq (p.2 j))

def positiveSection (p : (I → ℝ) × (J → ℝ)) : (I → ℝ) × (J → ℂ) :=
  (p.1, fun j => (Real.sqrt (p.2 j) : ℂ))

omit [Fintype I] [Fintype J] in
theorem positiveSection_continuous : Continuous (positiveSection (I := I) (J := J)) :=
  continuous_fst.prodMk (continuous_pi fun j =>
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ((continuous_apply j).comp continuous_snd)))

theorem normSq_positiveSection (t : ℝ) (ht : 0 ≤ t) :
    Complex.normSq (Real.sqrt t : ℂ) = t := by
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt ht]

def coefficientMoment (u : I → V) (w : J → V) : ((I → ℝ) × (J → ℝ)) →ₗ[ℝ] V :=
  (Fintype.linearCombination ℝ u).comp (LinearMap.fst ℝ _ _) +
    (Fintype.linearCombination ℝ w).comp (LinearMap.snd ℝ _ _)

theorem coefficientMoment_eval (u : I → V) (w : J → V)
    (p : (I → ℝ) × (J → ℝ)) :
    coefficientMoment u w p = (∑ i, p.1 i • u i) + ∑ j, p.2 j • w j := rfl

def coefficientSlice (u : I → V) (w : J → V) (ε : ℝ) (y : V) :
    Set ((I → ℝ) × (J → ℝ)) :=
  ((univ.pi (fun _ : I => Ioo (-ε) ε)) ×ˢ (univ.pi (fun _ : J => Ico 0 ε))) ∩
    (coefficientMoment u w ⁻¹' {y})

theorem coefficientSlice_convex (u : I → V) (w : J → V) (ε : ℝ) (y : V) :
    Convex ℝ (coefficientSlice u w ε y) :=
  ((convex_pi fun _ _ => convex_Ioo _ _).prod
    (convex_pi fun _ _ => convex_Ico _ _)).inter ((convex_singleton y).linear_preimage _)

theorem coeffProjection_mem (u : I → V) (w : J → V) (ε : ℝ) (y : V)
    {p : (I → ℝ) × (J → ℂ)} (hp : p ∈ radialSlice u w ε y) :
    coeffProjection p ∈ coefficientSlice u w ε y := by
  refine ⟨⟨fun i _ => abs_lt.mp (hp.1 i),fun j _ =>
    ⟨Complex.normSq_nonneg _,hp.2.1 j⟩⟩,?_⟩
  exact hp.2.2

theorem positiveSection_mem (u : I → V) (w : J → V) (ε : ℝ) (y : V)
    {b : (I → ℝ) × (J → ℝ)} (hb : b ∈ coefficientSlice u w ε y) :
    positiveSection b ∈ radialSlice u w ε y := by
  have hz (j : J) : Complex.normSq ((positiveSection b).2 j) = b.2 j :=
    normSq_positiveSection _ (hb.1.2 j (mem_univ _)).1
  refine ⟨fun i => abs_lt.mpr (hb.1.1 i (mem_univ _)),fun j => (hz j).trans_lt
    (hb.1.2 j (mem_univ _)).2,?_⟩
  change (∑ i, b.1 i • u i) + ∑ j, Complex.normSq ((positiveSection b).2 j) • w j = y
  simp only [hz, ← coefficientMoment_eval]
  exact hb.2

private theorem same_normSq_path (z : ℂ) :
    JoinedIn {v : ℂ | Complex.normSq v = Complex.normSq z} z (Real.sqrt (Complex.normSq z) : ℂ) := by
  have hroot : Real.sqrt (Complex.normSq z) = ‖z‖ := by
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
  let γ : unitInterval → ℂ := fun t =>
    (‖z‖ : ℂ) * Complex.exp ((((1 - (t : ℝ)) * Complex.arg z : ℝ) : ℂ) * Complex.I)
  have hγ : Continuous γ := by
    unfold γ
    fun_prop
  refine ⟨⟨⟨γ,hγ⟩,?_,?_⟩,?_⟩
  · simp [γ, Complex.norm_mul_exp_arg_mul_I]
  · simp [γ, hroot]
  · intro t
    change Complex.normSq (γ t) = Complex.normSq z
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    unfold γ
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]

/-- Rotate each nonzero complex factor along its true circle; at zero
the same sphere argument gives the constant path. -/
theorem to_positive_section (u : I → V) (w : J → V) (ε : ℝ) (y : V)
    {p : (I → ℝ) × (J → ℂ)} (hp : p ∈ radialSlice u w ε y) :
    JoinedIn (radialSlice u w ε y) p (positiveSection (coeffProjection p)) := by
  let γ := fun j : J => same_normSq_path (p.2 j)
  refine ⟨(Path.refl p.1).prod (Path.pi (fun j => (γ j).somePath)),?_⟩
  intro t
  have hz (j : J) :
      Complex.normSq ((γ j).somePath t) = Complex.normSq (p.2 j) := (γ j).somePath_mem t
  change (∀ i, |p.1 i| < ε) ∧ (∀ j, Complex.normSq ((γ j).somePath t) < ε) ∧
    (∑ i, p.1 i • u i) + ∑ j, Complex.normSq ((γ j).somePath t) • w j = y
  refine ⟨hp.1,fun j => (hz j).trans_lt (hp.2.1 j),?_⟩
  rw [show (∑ j, Complex.normSq ((γ j).somePath t) • w j) = ∑ j, Complex.normSq (p.2 j) • w j by simp only [hz]]
  exact hp.2.2

/-- Every nonempty exact fiber of the mixed radial box and disk product
is path connected. No global continuous choice of phase is necessary. -/
theorem radialSlice_isPathConnected (u : I → V) (w : J → V) (ε : ℝ) (y : V)
    (hn : (radialSlice u w ε y).Nonempty) :
    IsPathConnected (radialSlice u w ε y) := by
  apply isPathConnected_iff.mpr
  refine ⟨hn, fun p hp q hq => ?_⟩
  have hcp := coeffProjection_mem u w ε y hp
  have hcq := coeffProjection_mem u w ε y hq
  have hc := (coefficientSlice_convex u w ε y).isPathConnected ⟨_,hcp⟩
  have hm := (hc.joinedIn _ hcp _ hcq).map positiveSection_continuous
  exact (to_positive_section u w ε y hp).trans
    ((hm.mono (by rintro _ ⟨b,hb,rfl⟩; exact positiveSection_mem u w ε y hb)).trans
      (to_positive_section u w ε y hq).symm)

end CannasHarness.NativeWeightedRadialFiber
