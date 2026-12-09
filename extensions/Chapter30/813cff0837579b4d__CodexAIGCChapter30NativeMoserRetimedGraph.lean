import CannasHarness.CodexAIGCChapter30NativeMoserSpaceTimeForm

/-! The actual fixed-start Moser comparison, flattened in time only,
gives a globally smooth graph into the very same coupling cylinder. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Module ContinuousAlternatingMap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeConnectionComparison
open CannasHarness.Smooth.Ch26InvariantExtension

namespace CannasHarness.Smooth.Ch30NativeMoser

/-- The true smooth retiming has values in the closed physical band. -/
def moserRetimedComparisonTime (t : ℝ) : NativeMoserComparisonTime :=
  ⟨Real.smoothTransition t,Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

section Graph

variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace H M]

local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,H×ℝ)
local notation "IX" => (ModelWithCorners.prod 𝓘(ℝ,H) 𝓘(ℝ,ℝ))
local notation "IS" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,H))
local notation "T" => NativeMoserComparisonTime

local instance retimedGraphChart : ChartedSpace (H × ℝ) (M × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd H ℝ) (M × ℝ))

namespace NativeMoserComparisonCurves

variable {A B : Form H M 2} {η : Form H M 1}

/-- Graph of the same actual fixed-start flow after a smooth
closed-band retiming. Its second coordinate is literal physical time. -/
def retimedGraph (F : NativeMoserComparisonCurves A B η) (s : T)
    (a : ℝ × M) : M × ℝ :=
  (F.fixedEvolution s (a.2,Real.smoothTransition a.1),Real.smoothTransition a.1)

variable [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H] [T2Space M]

/-- The graph is smooth for *all real homotopy times*. This uses
smoothness within the legal physical band and the actual retiming
into that band; no derivative of the off-band convention is taken. -/
theorem retimedGraph_contMDiff (F : NativeMoserComparisonCurves A B η)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth) (s : T) :
    ContMDiff IS IC ∞ (F.retimedGraph s) := by
  let Q : ℝ × M → M × ℝ := fun a => (a.2,Real.smoothTransition a.1)
  have hR : ContMDiff IR IR ∞ Real.smoothTransition := Real.smoothTransition.contDiff.contMDiff
  have hR' : ContMDiff IS IR ∞ (fun a : ℝ × M => Real.smoothTransition a.1) :=
    hR.comp contMDiff_fst
  have hQ : ContMDiff IS IX ∞ Q := (show ContMDiff IS IH ∞ (@Prod.snd ℝ M) from
    contMDiff_snd).prodMk hR'
  have hmaps : MapsTo Q (Set.univ : Set (ℝ × M))
      ((Set.univ : Set M) ×ˢ Set.Icc (0:ℝ) 1) :=
    fun a _ => ⟨Set.mem_univ _,(moserRetimedComparisonTime a.1).property⟩
  have hX : ContMDiff IS IH ∞ (F.fixedEvolution s ∘ Q) :=
    contMDiffOn_univ.mp ((F.fixedEvolution_contMDiffOn hA hB hη s).comp hQ.contMDiffOn hmaps)
  have hs : ContMDiff IS IX ∞ (F.retimedGraph s) := hX.prodMk hR'
  rw [modelWithCornersSelf_prod]
  exact hs

/-- Actual tangent to the graph along homotopy time: the actual
Moser generator and physical time speed are multiplied by the same
derivative of the retiming, including when that derivative is zero. -/
theorem retimedGraph_time_direction (F : NativeMoserComparisonCurves A B η)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth) (s : T) (r : ℝ) (p : M) :
    (mfderiv IS IC (F.retimedGraph s) (r,p) : (ℝ×H) →L[ℝ] (H×ℝ)) (1,0) =
      ((deriv Real.smoothTransition r) •
        (nativeMoserJointSection A B η
          (Real.smoothTransition r,F.fixedEvolution s (p,Real.smoothTransition r))).2,
        deriv Real.smoothTransition r) := by
  let τ := moserRetimedComparisonTime r
  let k := deriv Real.smoothTransition r
  let Y : H := (nativeMoserJointSection A B η
    (τ.val,F.fixedEvolution s (p,τ.val))).2
  let ρ := Real.smoothTransition
  let D : ℝ →L[ℝ] ℝ := (1 : ℝ →L[ℝ] ℝ).smulRight k
  let L : ℝ →L[ℝ] H := (1 : ℝ →L[ℝ] ℝ).smulRight Y
  let φ : ℝ → M := fun t => F.fixedEvolution s (p,t)
  have hρD : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff
  have hρ' : HasDerivAt ρ k r := (hρD.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hρ : HasMFDerivAt IR IR ρ r D := hρ'.hasFDerivAt.hasMFDerivAt
  have hφ : HasMFDerivWithinAt IR IH φ (Set.Icc (0:ℝ) 1) (ρ r) L :=
    (F.fixedEvolution_solvedWithin s τ p).1
  have hφρW : HasMFDerivWithinAt IR IH (φ ∘ ρ) Set.univ r (L.comp D) :=
    hφ.comp r hρ.hasMFDerivWithinAt (fun t _ => (moserRetimedComparisonTime t).property)
  have hφρ : HasMFDerivAt IR IH (φ ∘ ρ) r (L.comp D) := hφρW.hasMFDerivAt univ_mem
  let W : (ℝ×H) →L[ℝ] (H×ℝ) := mfderiv IS IC (F.retimedGraph s) (r,p)
  let J : ℝ →L[ℝ] (ℝ×H) := (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] H)
  let line : ℝ → ℝ × M := fun t => (t,p)
  have hline : HasMFDerivAt IR IS line r J := by
    have h1 : HasMFDerivAt IR IR (id : ℝ → ℝ) r (ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivAt_id (I := IR) r
    have h2 : HasMFDerivAt IR IH (fun _ : ℝ => p) r (0 : ℝ →L[ℝ] H) :=
      hasMFDerivAt_const (I := IR) (I' := IH) p r
    exact h1.prodMk h2
  have hG : HasMFDerivAt IS IC (F.retimedGraph s) (r,p) W :=
    ((F.retimedGraph_contMDiff hA hB hη s (r,p)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hline1 : HasMFDerivAt IR IC (F.retimedGraph s ∘ line) r (W.comp J) :=
    hG.comp r hline
  have hline2 : HasMFDerivAt IR IC (F.retimedGraph s ∘ line) r ((L.comp D).prod D) := by
    rw [modelWithCornersSelf_prod]
    exact hφρ.prodMk hρ
  have he : (W.comp J : ℝ →L[ℝ] H×ℝ) = (L.comp D).prod D :=
    hline1.mfderiv.symm.trans hline2.mfderiv
  have h1 := congrArg (fun L' : ℝ →L[ℝ] H×ℝ => L' 1) he
  change W (1,0) = (((1:ℝ) • k) • Y,(1:ℝ) • k) at h1
  change W (1,0) = (k • Y,k)
  simpa only [one_smul] using h1

/-- True graph derivative of any spatial direction has zero physical
time component. The parameter is held fixed and no slope is assumed. -/
theorem retimedGraph_spatial_time_zero (F : NativeMoserComparisonCurves A B η)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    (s : T) (r : ℝ) (p : M) (v : H) :
    ((mfderiv IS IC (F.retimedGraph s) (r,p) : (ℝ×H) →L[ℝ] (H×ℝ)) (0,v)).2 = 0 := by
  let ρ := Real.smoothTransition
  let W : (ℝ×H) →L[ℝ] (H×ℝ) := mfderiv IS IC (F.retimedGraph s) (r,p)
  have hS : MDifferentiableAt IC IR (@Prod.snd M ℝ) (F.retimedGraph s (r,p)) := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_snd
  have hG := (F.retimedGraph_contMDiff hA hB hη s (r,p)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (r,p) hS hG
  have hρS : ContMDiff IR IR ∞ ρ := Real.smoothTransition.contDiff.contMDiff
  have hρ : MDifferentiableAt IR IR ρ r := (hρS r).mdifferentiableAt (by simp)
  have hFst : MDifferentiableAt IS IR (@Prod.fst ℝ M) (r,p) := mdifferentiableAt_fst
  have h2 := mfderiv_comp (r,p) hρ hFst
  have hS' : (mfderiv IC IR (@Prod.snd M ℝ) (F.retimedGraph s (r,p)) : H×ℝ →L[ℝ] ℝ) =
      ContinuousLinearMap.snd ℝ H ℝ := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_snd
  have hFst' : (mfderiv IS IR (@Prod.fst ℝ M) (r,p) : ℝ×H →L[ℝ] ℝ) =
      ContinuousLinearMap.fst ℝ ℝ H := mfderiv_fst
  let D : ℝ →L[ℝ] ℝ := mfderiv IR IR ρ r
  have hn1 : (mfderiv IS IR (ρ ∘ (@Prod.fst ℝ M)) (r,p) : ℝ×H →L[ℝ] ℝ) =
      (ContinuousLinearMap.snd ℝ H ℝ).comp W := by
    change (mfderiv IS IR ((@Prod.snd M ℝ) ∘ F.retimedGraph s) (r,p) : ℝ×H →L[ℝ] ℝ) = _
    have hX :
        (mfderiv IS IR ((@Prod.snd M ℝ) ∘ F.retimedGraph s) (r,p) : ℝ×H →L[ℝ] ℝ) =
          (mfderiv IC IR (@Prod.snd M ℝ) (F.retimedGraph s (r,p))).comp W := h1
    rw [hS'] at hX
    exact hX
  have hn2 : (mfderiv IS IR (ρ ∘ (@Prod.fst ℝ M)) (r,p) : ℝ×H →L[ℝ] ℝ) =
      D.comp (ContinuousLinearMap.fst ℝ ℝ H) := by
    have hx : (mfderiv IS IR (ρ ∘ (@Prod.fst ℝ M)) (r,p) : ℝ×H →L[ℝ] ℝ) =
        D.comp (mfderiv IS IR (@Prod.fst ℝ M) (r,p)) := h2
    rw [hFst'] at hx
    exact hx
  have h := congrArg (fun E' : (ℝ×H) →L[ℝ] ℝ => E' (0,v)) (hn1.symm.trans hn2)
  change (W (0,v)).2 = D (0:ℝ) at h
  change (W (0,v)).2 = 0
  rwa [_root_.map_zero] at h

/-- The time contraction of the pullback on the actual retimed Moser
graph vanishes, in precisely the operator used by the established
cylinder homotopy. -/
theorem retimedGraph_vertical_zero (F : NativeMoserComparisonCurves A B η)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    (hD : η.exteriorDerivative = B-A) (s : T) (r : ℝ) (p : M) :
    manifoldCylinderVertical (E := H) (F.retimedGraph s) (nativeMoserSpaceTimeForm A η) r p = 0 := by
  let W : (ℝ×H) →L[ℝ] (H×ℝ) := mfderiv IS IC (F.retimedGraph s) (r,p)
  let τ := moserRetimedComparisonTime r
  let x := F.fixedEvolution s (p,τ.val)
  let a := deriv Real.smoothTransition r
  let Y : H := (nativeMoserJointSection A B η (τ.val,x)).2
  have ht : W (1,0) = (a • Y,a) := F.retimedGraph_time_direction hA hB hη s r p
  have hreg : (τ.val,x) ∈ nativeMoserRegularDomain A B :=
    (F.fixedEvolution_solvedWithin s τ p).2
  apply ContinuousAlternatingMap.ext
  intro v
  have hs : (W (0,v 0)).2 = 0 := F.retimedGraph_spatial_time_zero hA hB hη s r p (v 0)
  have he : W (0,v 0) = ((W (0,v 0)).1,0) := Prod.ext rfl hs
  have hx : F.retimedGraph s (r,p) = (x,τ.val) := rfl
  unfold manifoldCylinderVertical cylinderVertical
  rw [compContinuousLinearMap_apply,curryLeft_apply_apply,compContinuousLinearMap_apply]
  change (nativeMoserSpaceTimeForm A η (F.retimedGraph s (r,p)))
    (fun i : Fin 2 => W (Matrix.vecCons (1,0) (fun j : Fin 1 => (0,v j)) i)) = 0
  have hvec :
      (fun i : Fin 2 => W (Matrix.vecCons (1,0) (fun j : Fin 1 => (0,v j)) i)) =
        ![W (1,0),W (0,v 0)] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec]
  change Form.eval₂ (nativeMoserSpaceTimeForm A η) (F.retimedGraph s (r,p))
    (W (1,0)) (W (0,v 0)) = 0
  rw [ht,he,hx]
  exact nativeMoserSpaceTimeForm_actual_mixed_zero A B η hη hD (τ.val,x) hreg a ((W (0,v 0)).1)

end NativeMoserComparisonCurves
end Graph
end CannasHarness.Smooth.Ch30NativeMoser
