import CannasHarness.HW23ActualFixedPointTangent
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Finite cyclic local rigidity of a genuine circle automorphism with
identity tangent derivative. Only finite coordinate averaging, no compact
Haar averaging or linearization of the whole circle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Function Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.HW23ActualFiniteOrderRigidity
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local instance : ChartedSpace ℝ RadianCircle :=
  actualAddCircleChartedSpace _ Real.two_pi_pos
local instance : IsManifold 𝓘(ℝ,ℝ) ∞ RadianCircle :=
  actualAddCircle_isManifold _ Real.two_pi_pos

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)

variable (p : M)
local notation "c" => extChartAt IE p
local notation "z₀" => (extChartAt IE p) p

def FiniteActionSmooth : Prop :=
  ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
    (fun gq : RadianCircle × M => gq.1 +ᵥ gq.2)

variable
  (hA : FiniteActionSmooth (E := E) (M := M))
  (g : RadianCircle) (hpFix : g +ᵥ p = p)

def FiniteFixedTangentId : Prop :=
  actualFixedTangent IE p g = ContinuousLinearMap.id ℝ E

variable (hT : FiniteFixedTangentId (E := E) p g)

/-- The actual powers of a single circle element, not an abstract
finite collection of maps supplied with their own compatibility. -/
def finitePowerAt (k : ℕ) (q : M) : M :=
  (k • g) +ᵥ q

omit [TopologicalSpace M] [IsManifold IE ∞ M] in
include hpFix in
theorem finitePowerAt_fixes (k : ℕ) :
    finitePowerAt g k p = p := by
  induction k with
  | zero => simp only [finitePowerAt,zero_nsmul,zero_vadd]
  | succ k ih =>
    change ((k + 1) • g) +ᵥ p = p
    rw [succ_nsmul,add_vadd,hpFix]
    exact ih

omit [IsManifold IE ∞ M] in
include hA in
theorem finitePowerAt_smooth (k : ℕ) :
    ContMDiff IE IE ∞ (finitePowerAt (M := M) g k) :=
  actualFixedActionSlice_smooth IE hA (k • g)

omit [IsManifold IE ∞ M] in
include hA hpFix hT in
private theorem finitePower_derivative (k : ℕ) :
    actualFixedTangent IE p (k • g) =
      ContinuousLinearMap.id ℝ E := by
  induction k with
  | zero =>
    rw [zero_nsmul,actualFixedTangent_zero]
  | succ k ih =>
    have hF : MDifferentiableAt IE IE (finitePowerAt g k) p :=
      (finitePowerAt_smooth hA g k).contMDiffAt.mdifferentiableAt (by simp)
    have hG := ((actualFixedActionSlice_smooth IE hA g).contMDiffAt (x := p)).mdifferentiableAt
      (by simp)
    let FG : M → M := finitePowerAt g k ∘ (fun q : M => g +ᵥ q)
    have heq : finitePowerAt (M := M) g k.succ = FG := by
      funext q
      change ((k + 1) • g) +ᵥ q = (k • g) +ᵥ (g +ᵥ q)
      rw [succ_nsmul,add_vadd]
    change (show E →L[ℝ] E from mfderiv IE IE (finitePowerAt g k.succ) p) = _
    rw [heq]
    have hc : (show E →L[ℝ] E from mfderiv IE IE FG p) =
        (show E →L[ℝ] E from mfderiv IE IE (finitePowerAt g k) (g +ᵥ p)).comp
          (actualFixedTangent IE p g) :=
      mfderiv_comp_of_eq (y := p) hF hG hpFix
    have hT' : actualFixedTangent IE p g = ContinuousLinearMap.id ℝ E := hT
    rw [hc,hT',ContinuousLinearMap.comp_id]
    exact (congrArg (fun q : M => (show E →L[ℝ] E from mfderiv IE IE (finitePowerAt g k) q))
      hpFix).trans ih

/-- The finite average of the *ordinary* coordinates of the genuine orbit
under the chosen element. -/
def finiteCoordinateAverage (n : ℕ) (y : E) : E :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, c (finitePowerAt g k ((c).symm y))

include hA hpFix hT in
private theorem finiteCoordinateAverage_strictJet (n : ℕ) (hn : n ≠ 0) :
    HasStrictFDerivAt (finiteCoordinateAverage p g n)
      (ContinuousLinearMap.id ℝ E) z₀ := by
  let F : ℕ → E → E := fun k y => c (finitePowerAt g k ((c).symm y))
  have hp : p ∈ (c).source := mem_extChartAt_source p
  have hz : z₀ ∈ (c).target := (c).map_source hp
  have hInv : ContMDiffAt IE IE ∞ (c).symm z₀ := by
    apply (contMDiffWithinAt_extChartAt_symm_range p hz).contMDiffAt
    simp only [modelWithCornersSelf_coe,range_id,univ_mem]
  have hS (k : ℕ) : ContDiffAt ℝ ∞ (F k) z₀ := by
    have hL : ContMDiffAt IE IE ∞ (finitePowerAt g k ∘ (c).symm) z₀ :=
      (finitePowerAt_smooth hA g k).contMDiffAt.comp z₀ hInv
    have hR : ContMDiffAt IE IE ∞ c (finitePowerAt g k ((c).symm z₀)) := by
      rw [(c).left_inv hp,finitePowerAt_fixes p g hpFix k]
      exact contMDiffAt_extChartAt
    exact (hR.comp z₀ hL).contDiffAt
  have hDer (k : ℕ) : fderiv ℝ (F k) z₀ = ContinuousLinearMap.id ℝ E := by
    let K : M → M := finitePowerAt g k
    have hk := finitePowerAt_fixes p g hpFix k
    have hd : MDifferentiableAt IE IE K p :=
      (finitePowerAt_smooth hA g k).contMDiffAt.mdifferentiableAt (by simp)
    have hE := finitePower_derivative p hA g hpFix hT k
    change (show E →L[ℝ] E from mfderiv IE IE K p) = _ at hE
    unfold mfderiv at hE
    rw [if_pos hd,modelWithCornersSelf_coe,range_id,fderivWithin_univ] at hE
    change fderiv ℝ ((extChartAt IE (K p)) ∘ K ∘ (c).symm) z₀ = _ at hE
    have hkk : K p = p := hk
    rw [hkk] at hE
    exact hE
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hs : ContDiffAt ℝ ∞ (finiteCoordinateAverage p g n) z₀ :=
    (ContDiffAt.sum (s := Finset.range n) (fun k _ => hS k)).const_smul _
  have hSum : HasFDerivAt (fun y => ∑ k ∈ Finset.range n, F k y)
      (∑ k ∈ Finset.range n, ContinuousLinearMap.id ℝ E) z₀ := by
    apply HasFDerivAt.fun_sum
    intro k _
    simpa only [hDer k] using ((hS k).differentiableAt (by simp)).hasFDerivAt
  have hJ : HasFDerivAt (finiteCoordinateAverage p g n)
      (ContinuousLinearMap.id ℝ E) z₀ := by
    change HasFDerivAt ((n : ℝ)⁻¹ • (fun y => ∑ k ∈ Finset.range n, F k y)) _ z₀
    simpa only [Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul,inv_mul_cancel₀ hnR,one_smul] using hSum.const_smul ((n : ℝ)⁻¹)
  rw [← hJ.fderiv]
  exact hs.hasStrictFDerivAt (by simp)

omit [IsManifold IE ∞ M] in
private theorem finiteCoordinateAverage_invariant (n : ℕ) (hOrder : n • g = 0)
    {q : M} (hq : q ∈ (c).source) (hgq : g +ᵥ q ∈ (c).source) :
    finiteCoordinateAverage p g n (c (g +ᵥ q)) =
      finiteCoordinateAverage p g n (c q) := by
  rw [finiteCoordinateAverage,finiteCoordinateAverage,(c).left_inv hgq,(c).left_inv hq]
  let f : ℕ → E := fun k => c (finitePowerAt g k q)
  have hShift (k : ℕ) : c (finitePowerAt g k (g +ᵥ q)) = f (k + 1) := by
    change c ((k • g) +ᵥ (g +ᵥ q)) = c (((k + 1) • g) +ᵥ q)
    rw [succ_nsmul,add_vadd]
  simp_rw [hShift]
  congr 1
  cases n with
  | zero => simp
  | succ m =>
    have hend : f (m + 1) = f 0 := by
      change c ((((m + 1 : ℕ) • g)) +ᵥ q) = c (((0 : ℕ) • g) +ᵥ q)
      rw [hOrder,zero_nsmul]
    calc
      (∑ k ∈ Finset.range m.succ, f (k + 1)) =
          (∑ k ∈ Finset.range m, f (k + 1)) + f (m + 1) :=
        Finset.sum_range_succ (fun k => f (k + 1)) m
      _ = (∑ k ∈ Finset.range m, f (k + 1)) + f 0 := by rw [hend]
      _ = ∑ k ∈ Finset.range m.succ, f k := (Finset.sum_range_succ' f m).symm

variable [CompleteSpace E]

include hA hpFix hT in
/-- An actual finite-order circle element with the identity derivative
at its fixed point fixes a neighborhood pointwise. The neighborhood
may be chosen open, and all of its finitely many native powers lie in
the same chart. -/
theorem finiteOrderCircleElement_fixes_open_of_tangentId
    (n : ℕ) (hn : n ≠ 0) (hOrder : n • g = 0) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      (∀ q ∈ U, g +ᵥ q = q) ∧
      ∀ q ∈ U, ∀ k ∈ Finset.range n, finitePowerAt g k q ∈ (c).source := by
  let A : E → E := finiteCoordinateAverage p g n
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  have hD : HasStrictFDerivAt A (L : E →L[ℝ] E) z₀ :=
    finiteCoordinateAverage_strictJet p hA g hpFix hT n hn
  let V : OpenPartialHomeomorph E E := hD.toOpenPartialHomeomorph A
  have hV : z₀ ∈ V.source := hD.mem_toOpenPartialHomeomorph_source
  have hp : p ∈ (c).source := mem_extChartAt_source p
  have hsrc : (c).source ∈ 𝓝 p := extChartAt_source_mem_nhds p
  have hCC : ContinuousAt (c : M → E) p := continuousAt_extChartAt p
  have hG : ContinuousAt (fun q : M => g +ᵥ q) p :=
    (actualFixedActionSlice_smooth IE hA g).continuous.continuousAt
  have hGS : ∀ᶠ q in 𝓝 p, g +ᵥ q ∈ (c).source := by
    apply hG.preimage_mem_nhds
    rwa [hpFix]
  have hCV : ∀ᶠ q in 𝓝 p, c q ∈ V.source :=
    hCC.preimage_mem_nhds (V.open_source.mem_nhds hV)
  have hCG0 : ContinuousAt (c : M → E) (g +ᵥ p) := by rwa [hpFix]
  have hCG : ContinuousAt (fun q : M => c (g +ᵥ q)) p := hCG0.comp hG
  have hCGV : ∀ᶠ q in 𝓝 p, c (g +ᵥ q) ∈ V.source := by
    apply hCG.preimage_mem_nhds
    rw [hpFix]
    exact V.open_source.mem_nhds hV
  have hAll : ∀ᶠ q in 𝓝 p, ∀ k ∈ Finset.range n, finitePowerAt g k q ∈ (c).source := by
    rw [eventually_all_finset]
    intro k _
    apply (finitePowerAt_smooth hA g k).continuous.continuousAt.preimage_mem_nhds
    rwa [finitePowerAt_fixes p g hpFix k]
  have hEq : ∀ᶠ q in 𝓝 p, g +ᵥ q = q ∧
      ∀ k ∈ Finset.range n, finitePowerAt g k q ∈ (c).source := by
    filter_upwards [hsrc,hGS,hCV,hCGV,hAll] with q hq hgq hv hgv hqAll
    refine ⟨(c).injOn hgq hq (V.injOn hgv hv ?_),hqAll⟩
    exact finiteCoordinateAverage_invariant p g n hOrder hq hgq
  obtain ⟨U,hU,hOpen,hpU⟩ := mem_nhds_iff.mp hEq
  exact ⟨U,hOpen,hpU,fun q hq => (hU hq).1,fun q hq => (hU hq).2⟩

#print axioms finitePowerAt_fixes
#print axioms finitePowerAt_smooth
#print axioms finiteOrderCircleElement_fixes_open_of_tangentId
end CannasHarness.Smooth.HW23ActualFiniteOrderRigidity
