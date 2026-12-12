import CannasHarness.Chapter27ActualHW21IneffectiveIntegralCircle
import CannasHarness.Chapter27ActualRestrictedMomentMap
import Mathlib.Data.Fintype.Card

/-! The literal codimension-one coordinate subtorus, its smooth inclusion,
original native moment restriction, and equality of the whole action
image on the unchanged original manifold. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology ContinuousLinearMap
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HW21Ineffective
open Ch27GeneralConvexity Ch27HW21RealHessian
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

variable {K : Type} [Fintype K] [DecidableEq K]
abbrev HW21OffAxis (j : K) := {i : K // i ≠ j}
local notation "T" => (K → Circle)
local notation "B" => CircleProductModel K
local notation "IT" => 𝓘(ℝ,B)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance hw21FullChart : ChartedSpace B T := standardCircleProductChartedSpace K
local instance hw21FullLie : LieGroup IT ∞ T := standardCircleProductLieGroup K
local instance hw21SubChart (j : K) : ChartedSpace (CircleProductModel (HW21OffAxis j))
    (HW21OffAxis j → Circle) := standardCircleProductChartedSpace (HW21OffAxis j)
local instance hw21SubLie (j : K) : LieGroup 𝓘(ℝ,CircleProductModel (HW21OffAxis j)) ∞
    (HW21OffAxis j → Circle) := standardCircleProductLieGroup (HW21OffAxis j)

theorem hw21OffAxis_card (j : K) : Fintype.card (HW21OffAxis j) = Fintype.card K - 1 := by
  rw [Fintype.card_subtype_compl (fun i : K => i = j),Fintype.card_subtype_eq]

theorem hw21OffAxis_nativeRank (j : K) :
    Module.finrank ℝ (CircleProductModel (HW21OffAxis j)) = Fintype.card K - 1 := by
  rw [Module.finrank_pi_fintype]
  simp

/-- Insert the unit phase in the omitted actual coordinate. -/
def hw21OffAxisEmbedding (j : K) : (HW21OffAxis j → Circle) →* T where
  toFun z i := if h : i = j then 1 else z ⟨i,h⟩
  map_one' := by
    funext i
    by_cases h : i = j <;> simp [h]
  map_mul' a b := by
    funext i
    by_cases h : i = j <;> simp [h]

omit [Fintype K] in
@[simp] theorem hw21OffAxisEmbedding_pivot (j : K) (z : HW21OffAxis j → Circle) :
    hw21OffAxisEmbedding j z j = 1 := by
  simp [hw21OffAxisEmbedding]

omit [Fintype K] in
@[simp] theorem hw21OffAxisEmbedding_off (j : K) (z : HW21OffAxis j → Circle) (i : HW21OffAxis j) :
    hw21OffAxisEmbedding j z i.val = z i := by
  simp [hw21OffAxisEmbedding,i.property]

/-- The group restriction to the other coordinates is a genuine smooth
left inverse, not only pointwise existence of a lift. -/
def hw21OffAxisProjection (j : K) : T →* (HW21OffAxis j → Circle) where
  toFun z i := z i.val
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Fintype K] in
theorem hw21OffAxis_leftInverse (j : K) :
    LeftInverse (hw21OffAxisProjection j) (hw21OffAxisEmbedding j) := by
  intro z
  funext i
  exact hw21OffAxisEmbedding_off j z i

omit [Fintype K] in
theorem hw21OffAxisEmbedding_range (j : K) :
    Set.range (hw21OffAxisEmbedding j) = {g : T | g j = 1} := by
  ext g
  constructor
  · rintro ⟨z,rfl⟩
    exact hw21OffAxisEmbedding_pivot j z
  · intro h
    refine ⟨hw21OffAxisProjection j g,?_⟩
    funext i
    by_cases hi : i = j
    · subst i
      exact (hw21OffAxisEmbedding_pivot j _).trans h.symm
    · exact hw21OffAxisEmbedding_off j (hw21OffAxisProjection j g) ⟨i,hi⟩

theorem hw21OffAxisEmbedding_smooth (j : K) :
    ContMDiff 𝓘(ℝ,CircleProductModel (HW21OffAxis j)) IT ∞ (hw21OffAxisEmbedding j) := by
  apply standardCircleProduct_contMDiff_of_coords K _ _
  intro i
  by_cases hi : i = j
  · subst i
    simpa only [hw21OffAxisEmbedding_pivot] using (contMDiff_const :
      ContMDiff 𝓘(ℝ,CircleProductModel (HW21OffAxis j)) (𝓡 1) ∞
        (fun _ : HW21OffAxis j → Circle => (1:Circle)))
  · simpa only [hw21OffAxisEmbedding_off j _ ⟨i,hi⟩] using
      standardCircleProduct_eval_contMDiff (HW21OffAxis j) ⟨i,hi⟩

theorem hw21OffAxisProjection_smooth (j : K) :
    ContMDiff IT 𝓘(ℝ,CircleProductModel (HW21OffAxis j)) ∞ (hw21OffAxisProjection j) := by
  apply standardCircleProduct_contMDiff_of_coords (HW21OffAxis j) _ _
  intro i
  exact standardCircleProduct_eval_contMDiff K i.val

theorem hw21OffAxisEmbedding_closedEmbedding (j : K) :
    Topology.IsClosedEmbedding (hw21OffAxisEmbedding j) :=
  (hw21OffAxisEmbedding_smooth j).continuous.isClosedEmbedding (hw21OffAxis_leftInverse j).injective

theorem hw21OffAxisEmbedding_immersion (j : K) (z : HW21OffAxis j → Circle) :
    Injective (mfderiv 𝓘(ℝ,CircleProductModel (HW21OffAxis j)) IT (hw21OffAxisEmbedding j) z) := by
  let I := 𝓘(ℝ,CircleProductModel (HW21OffAxis j))
  let emb := hw21OffAxisEmbedding j
  let pr := hw21OffAxisProjection j
  have h := mfderiv_comp (I := I) (I' := IT) (I'' := I) z
    ((hw21OffAxisProjection_smooth j).mdifferentiableAt (x := emb z) (by simp))
    ((hw21OffAxisEmbedding_smooth j).mdifferentiableAt (x := z) (by simp))
  rw [(hw21OffAxis_leftInverse j).id,mfderiv_id] at h
  apply Function.LeftInverse.injective (g := mfderiv IT I pr (emb z))
  intro v
  exact (DFunLike.congr_fun h v).symm

/-- Insert zero in the true period-one Lie-coordinate direction. -/
def hw21OffAxisRealExtend (j : K) (a : HW21OffAxis j → ℝ) : K → ℝ :=
  fun i => if h : i = j then 0 else a ⟨i,h⟩

theorem hw21OffAxisEmbedding_periodJet (j : K) (a : HW21OffAxis j → ℝ) :
    restrictionDerivative (D := B) (D' := CircleProductModel (HW21OffAxis j))
      (hw21OffAxisEmbedding j) (actualStockPeriodExponentialJet a) =
      actualStockPeriodExponentialJet (hw21OffAxisRealExtend j a) := by
  let u := hw21RealLine a
  let v := hw21RealLine (hw21OffAxisRealExtend j a)
  let emb := hw21OffAxisEmbedding j
  have hE : (emb : (HW21OffAxis j → Circle) → T) ∘ u = v := by
    funext t i
    by_cases hi : i = j
    · subst i
      change emb (u t) j = Circle.exp (2 * Real.pi * (t * hw21OffAxisRealExtend j a j))
      simp [emb,hw21OffAxisRealExtend]
    · change emb (u t) i = Circle.exp (2 * Real.pi * (t * hw21OffAxisRealExtend j a i))
      rw [hw21OffAxisEmbedding_off j (u t) ⟨i,hi⟩]
      change Circle.exp (2 * Real.pi * (t * a ⟨i,hi⟩)) = _
      simp [hw21OffAxisRealExtend,hi]
  have he := ((hw21OffAxisEmbedding_smooth j).mdifferentiableAt (x := u 0) (by simp)).hasMFDerivAt
  have ht := (he.comp (0:ℝ) (hw21RealLine_unitJet a)).mfderiv
  let L : (ℝ → T) → ℝ →L[ℝ] B := fun f => mfderiv IR IT f 0
  have hf : L v = toSpanSingleton ℝ (actualStockPeriodExponentialJet (hw21OffAxisRealExtend j a)) :=
    (hw21RealLine_unitJet (hw21OffAxisRealExtend j a)).mfderiv
  have hs := ht.symm.trans ((congrArg L hE).trans hf)
  have h0 : u 0 = 1 := hw21RealLine_zero a
  rw [h0] at hs
  have hout := congrArg (fun F : ℝ →L[ℝ] CircleProductModel K => F 1) hs
  change (restrictionDerivative (D := B) (D' := CircleProductModel (HW21OffAxis j)) emb)
    ((1:ℝ) • actualStockPeriodExponentialJet a) =
      (1:ℝ) • actualStockPeriodExponentialJet (hw21OffAxisRealExtend j a) at hout
  simpa only [one_smul] using hout

/-- Powers with nonzero integer exponent are genuinely onto the original
stock circle, including a negative exponent and nonprimitive columns. -/
theorem hw21Circle_zpow_surj (n : ℤ) (hn : n ≠ 0) : Surjective (fun z : Circle => z ^ n) := by
  intro z
  obtain ⟨r,hr⟩ := Circle.exp_surjective z
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  refine ⟨Circle.exp (r / (n:ℝ)),?_⟩
  change Circle.exp (r / (n:ℝ)) ^ n = z
  rw [← Circle.exp_intCast_mul,← hr]
  congr 1
  field_simp

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)

/-- The actual restricted action and its native covector restriction. -/
def hw21OffAxisAction (ψ : SmoothAction B T E M) (j : K) :
    SmoothAction (CircleProductModel (HW21OffAxis j)) (HW21OffAxis j → Circle) E M :=
  restrictedAction ψ (hw21OffAxisEmbedding j) (hw21OffAxisEmbedding_smooth j)

def hw21OffAxisMoment (μ : M → B →L[ℝ] ℝ) (j : K) :
    M → CircleProductModel (HW21OffAxis j) →L[ℝ] ℝ :=
  restrictedMoment (D' := CircleProductModel (HW21OffAxis j)) μ (hw21OffAxisEmbedding j)

omit [TopologicalSpace M] in
theorem hw21OffAxisMoment_period (μ : M → B →L[ℝ] ℝ) (j : K) (p : M) (a : HW21OffAxis j → ℝ) :
    hw21OffAxisMoment μ j p (actualStockPeriodExponentialJet a) =
      μ p (actualStockPeriodExponentialJet (hw21OffAxisRealExtend j a)) := by
  change μ p (restrictionDerivative (D := B) (D' := CircleProductModel (HW21OffAxis j))
    (hw21OffAxisEmbedding j) (actualStockPeriodExponentialJet a)) = _
  rw [hw21OffAxisEmbedding_periodJet]

theorem hw21OffAxisAction_hamiltonian (ψ : SmoothAction B T E M) (w : SymplecticForm E M)
    (μ : M → B →L[ℝ] ℝ) (hψ : ψ.IsSymplectic w) (hμ : IsMomentMap ψ w μ) (j : K) :
    (hw21OffAxisAction ψ j).IsSymplectic w ∧ IsMomentMap (hw21OffAxisAction ψ j) w (hw21OffAxisMoment μ j) :=
  ⟨restricted_symplectic ψ _ _ w hψ,restricted_isMomentMap ψ _ _ w μ hμ⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Every original phase gives one actual lower-dimensional phase
acting identically on all of M. The equality is in the whole set of
action transformations, not just on one orbit or on a level. -/
theorem hw21OffAxisAction_sameImage (ψ : SmoothAction B T E M)
    (k : K → ℤ) (j : K) (hj : k j ≠ 0)
    (hFix : ∀ (z : Circle) (p : M), ψ.action (fun i => z ^ (k i)) p = p) :
    Set.range (hw21OffAxisAction ψ j).action = Set.range ψ.action := by
  ext f
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨hw21OffAxisEmbedding j z,rfl⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨z,hz⟩ := hw21Circle_zpow_surj (k j) hj (g j)
    change z ^ (k j) = g j at hz
    let d : T := fun i => z ^ (k i)
    have h : (g * d⁻¹) j = 1 := by
      change g j * (z ^ (k j))⁻¹ = 1
      rw [hz,mul_inv_cancel]
    have hRange : g * d⁻¹ ∈ Set.range (hw21OffAxisEmbedding j) :=
      (hw21OffAxisEmbedding_range j).symm ▸ h
    obtain ⟨y,hy⟩ := hRange
    refine ⟨y,funext ?_⟩
    intro p
    change ψ.action (hw21OffAxisEmbedding j y) p = ψ.action g p
    rw [hy,ψ.mul]
    have hInv : ψ.action d⁻¹ p = p := by
      have he := ψ.mul d⁻¹ d p
      have hd : ψ.action d p = p := hFix z p
      rw [inv_mul_cancel,ψ.one,hd] at he
      exact he.symm
    rw [hInv]

#print axioms hw21OffAxis_nativeRank
#print axioms hw21OffAxisEmbedding_range
#print axioms hw21OffAxisEmbedding_immersion
#print axioms hw21OffAxisEmbedding_periodJet
#print axioms hw21OffAxisAction_hamiltonian
#print axioms hw21OffAxisAction_sameImage
end CannasHarness.Smooth.Ch27HW21Ineffective
