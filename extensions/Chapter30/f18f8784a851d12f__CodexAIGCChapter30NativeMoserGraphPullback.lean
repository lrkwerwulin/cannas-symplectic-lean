import CannasHarness.CodexAIGCChapter30NativeMoserRetimedGraph

/-! Actual endpoint pullback on the very same open-strip model.
This is the fixed-start Moser comparison, not the external collar. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped ContDiff Manifold Topology Interval
open Set Filter Function Module ContinuousAlternatingMap MeasureTheory
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeConnectionComparison
open CannasHarness.Smooth.Ch26InvariantExtension

namespace CannasHarness.Smooth.Ch30NativeMoser

section Pullback

variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ,H) ∞ M]
    [FiniteDimensional ℝ H] [T2Space M]

local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,H×ℝ)
local notation "IV" => (ModelWithCorners.prod 𝓘(ℝ,H) 𝓘(ℝ,ℝ))
local notation "IS" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,H))
local notation "T" => NativeMoserComparisonTime

local instance graphPullbackChart : ChartedSpace (H × ℝ) (M × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd H ℝ) (M × ℝ))

local instance graphPullbackManifold : IsManifold 𝓘(ℝ,H×ℝ) ∞ (M × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,H)) (I' := 𝓘(ℝ,ℝ)) M ℝ

namespace NativeMoserComparisonCurves

variable {A B : Form H M 2} {η : Form H M 1}

set_option backward.isDefEq.respectTransparency false in
/-- Along a fixed time slice, the graph pullback of the actual
space-time form is the true time-slice pullback of the affine form. -/
theorem retimedGraph_pullback_slice (F : NativeMoserComparisonCurves A B η)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    (hD : η.exteriorDerivative = B-A) (s : T) (r : ℝ) :
    Form.pullback (E := H) (fun p => F.retimedGraph s (r,p)) (nativeMoserSpaceTimeForm A η) =
      Form.pullback (E := H) (fun p => F.eval ((s,p),moserRetimedComparisonTime r))
        (nativeAffineTwoForms A B (Real.smoothTransition r)) := by
  let τ := moserRetimedComparisonTime r
  let f : M → M := fun p => F.eval ((s,p),τ)
  have hf : ContMDiff IH IH ∞ f := F.fixedTime_contMDiff hA hB hη s τ
  have hGraph : (fun p => F.retimedGraph s (r,p)) = fun p => (f p,τ.val) := by
    funext p
    change (F.fixedEvolution s (p,τ.val),τ.val) = (f p,τ.val)
    rw [F.fixedEvolution_at_legal s τ p]
  rw [hGraph]
  funext p
  let D : H →L[ℝ] H := mfderiv IH IH f p
  let J : H →L[ℝ] (H×ℝ) := D.prod (0 : H →L[ℝ] ℝ)
  have hd₁ : HasMFDerivAt IH IH f p D := ((hf p).mdifferentiableAt (by simp)).hasMFDerivAt
  have hd₂ : HasMFDerivAt IH IR (fun _ : M => τ.val) p (0 : H →L[ℝ] ℝ) :=
    hasMFDerivAt_const (I := IH) (I' := IR) τ.val p
  have hd : HasMFDerivAt IH IC (fun p => (f p,τ.val)) p J := by
    rw [modelWithCornersSelf_prod]
    exact hd₁.prodMk hd₂
  apply ContinuousAlternatingMap.ext
  intro a
  let v : Fin 2 → H := fun i => a i
  have hE := nativeMoserSpaceTimeForm_eval A B η hη hD (f p,τ.val)
    (D (v 0),0) (D (v 1),0)
  have hm : (mfderiv IH IC (fun p => (f p,τ.val)) p : H →L[ℝ] H×ℝ) = J := hd.mfderiv
  have hLeft : (fun i : Fin 2 => (mfderiv IH IC (fun p => (f p,τ.val)) p : H →L[ℝ] H×ℝ) (v i)) =
      ![(D (v 0),0),(D (v 1),0)] := by
    funext i
    have hh := congrArg (fun W : H →L[ℝ] H×ℝ => W (v i)) hm
    fin_cases i <;> exact hh
  have hRight : (fun i : Fin 2 => D (v i)) = ![D (v 0),D (v 1)] := by
    funext i
    fin_cases i <;> rfl
  change (nativeMoserSpaceTimeForm A η (f p,τ.val))
      (fun i : Fin 2 => (mfderiv IH IC (fun p => (f p,τ.val)) p : H →L[ℝ] H×ℝ) (v i)) =
    (nativeAffineTwoForms A B τ.val (f p)) (fun i : Fin 2 => D (v i))
  calc
    _ = (nativeMoserSpaceTimeForm A η (f p,τ.val)) ![(D (v 0),0),(D (v 1),0)] :=
      congrArg (fun z : Fin 2 → H×ℝ => nativeMoserSpaceTimeForm A η (f p,τ.val) z) hLeft
    _ = (nativeAffineTwoForms A B τ.val (f p)) ![D (v 0),D (v 1)] := by
      simpa only [Form.eval₂,zero_mul,add_zero,sub_zero] using hE
    _ = _ :=
      (congrArg (fun z : Fin 2 → H => nativeAffineTwoForms A B τ.val (f p) z) hRight).symm

/-- The integral actually used by the genuine cylinder endpoint
theorem vanishes for this Moser graph. -/
theorem retimedGraph_cylinderPrimitive_zero (F : NativeMoserComparisonCurves A B η)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    (hD : η.exteriorDerivative = B-A) (s : T) (r₀ r₁ : ℝ) :
    manifoldCylinderPrimitive (E := H) (F.retimedGraph s) (nativeMoserSpaceTimeForm A η) r₀ r₁ = 0 := by
  funext p
  simp only [manifoldCylinderPrimitive,F.retimedGraph_vertical_zero hA hB hη hD s,
    intervalIntegral.integral_zero,Pi.zero_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The two true time-slice pullbacks of the affine symplectic forms
coincide along a single fixed-start Moser comparison. The times in
this statement are retimed values in the closed physical band. -/
theorem retimedGraph_affine_pullback_eq (F : NativeMoserComparisonCurves A B η)
    (hA : A.IsSmooth) (hAc : A.IsClosed) (hB : B.IsSmooth) (hη : η.IsSmooth)
    (hD : η.exteriorDerivative = B-A) (s : T) (r₀ r₁ : ℝ) :
    Form.pullback (E := H) (fun p => F.eval ((s,p),moserRetimedComparisonTime r₁))
        (nativeAffineTwoForms A B (Real.smoothTransition r₁)) =
      Form.pullback (E := H) (fun p => F.eval ((s,p),moserRetimedComparisonTime r₀))
        (nativeAffineTwoForms A B (Real.smoothTransition r₀)) := by
  letI : IsManifold IC ∞ (M×ℝ) := graphPullbackManifold
  let Ω : Form (H×ℝ) (M×ℝ) 2 := nativeMoserSpaceTimeForm A η
  let G : ℝ×M → M×ℝ := F.retimedGraph s
  have hG : ContMDiff IS IC ∞ G := F.retimedGraph_contMDiff hA hB hη s
  have hΩs : Ω.IsSmooth := nativeMoserSpaceTimeForm_isSmooth A η hA hη
  have hΩc : Ω.IsClosed := nativeMoserSpaceTimeForm_isClosed A η hA hAc hη
  have h := manifoldCylinderPrimitive_endpoint (E := H) (D := H×ℝ) (N := M×ℝ)
    G hG Ω hΩs hΩc r₀ r₁
  have h0 : (0 : Form H M 1).exteriorDerivative = 0 := by
    rw [← zero_smul ℝ η,nativeExteriorDerivative_smul,zero_smul]
  have hPrimitive : (manifoldCylinderPrimitive (E := H) G Ω r₀ r₁).exteriorDerivative = 0 :=
    (congrArg (fun γ : Form H M 1 => γ.exteriorDerivative)
      (F.retimedGraph_cylinderPrimitive_zero hA hB hη hD s r₀ r₁)).trans h0
  have hDiff := congrArg₂ (fun α β : Form H M 2 => α - β)
    (F.retimedGraph_pullback_slice hA hB hη hD s r₁)
    (F.retimedGraph_pullback_slice hA hB hη hD s r₀)
  exact sub_eq_zero.mp ((hPrimitive.symm.trans h).trans hDiff).symm

/-- The exact forward time-one Moser comparison pulls the second
form back to the first. Its underlying map is the already verified
fixed-start evolution, not an assumed ambient flow. -/
theorem actual_zero_to_one_pullback (F : NativeMoserComparisonCurves A B η)
    (hA : A.IsSmooth) (hAc : A.IsClosed) (hB : B.IsSmooth) (hη : η.IsSmooth)
    (hD : η.exteriorDerivative = B-A) :
    Form.pullback (E := H) (fun p => F.eval ((⟨0,by simp⟩,p),⟨1,by simp⟩)) B = A := by
  let t₀ : T := ⟨0,by simp⟩
  let t₁ : T := ⟨1,by simp⟩
  have he₀ : moserRetimedComparisonTime 0 = t₀ := by
    apply Subtype.ext
    exact Real.smoothTransition.zero
  have he₁ : moserRetimedComparisonTime 1 = t₁ := by
    apply Subtype.ext
    exact Real.smoothTransition.one
  have h := F.retimedGraph_affine_pullback_eq hA hAc hB hη hD t₀ 0 1
  have hid : (fun p => F.eval ((t₀,p),t₀)) = (id : M → M) := funext (fun p => F.initial (t₀,p))
  rw [he₀,he₁,Real.smoothTransition.zero,Real.smoothTransition.one,hid] at h
  have h₀ : nativeAffineTwoForms A B (0:ℝ) = A := by
    simp [nativeAffineTwoForms]
  have h₁ : nativeAffineTwoForms A B (1:ℝ) = B := by
    simp [nativeAffineTwoForms]
  rw [h₀,h₁] at h
  have hp : Form.pullback (E := H) (id : M → M) A = A := by
    funext p
    unfold Form.pullback
    rw [mfderiv_id]
    rfl
  rw [hp] at h
  exact h

end NativeMoserComparisonCurves
end Pullback

section ActualStrip

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]
    [FiniteDimensional ℝ E] [CompactSpace Z] [T2Space Z]

local instance graphStripCylinderChart : ChartedSpace (E × ℝ) (Z × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (Z × ℝ))

local instance graphStripCylinderManifold : IsManifold 𝓘(ℝ,E×ℝ) ∞ (Z × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) Z ℝ

variable (ε : ℝ)
local notation "S" => NativeMoserStripType (Z := Z) ε
local notation "V" => E × ℝ
local notation "T" => NativeMoserComparisonTime

/-- Time-one pullback for the exact previously constructed strip
comparison and its actual relative primitive. The hypotheses only
concern the given product strip; there is no ambient collar claim. -/
theorem nativeStripMoser_actual_zero_to_one_pullback (a : NativeCircleAction E Z)
    (A B : Form V S 2) (hε : 0 < ε)
    (hAsm : A.IsSmooth) (hAcl : A.IsClosed) (hBsm : B.IsSmooth)
    (hΔ : (B-A).IsSmooth) (hΔcl : (B-A).IsClosed)
    (h₀ : Form.pullback (E := E) (nativeStripZero ε hε) (B-A) = 0)
    (hH : (nativeMoserStripAction ε a).Horizontal (B-A))
    (hA : ∀ (p : S) (v : V), Form.eval₂ A p (nativeStripMoserPeriodOneGenerator ε a p) v = v.2)
    (hB : ∀ (p : S) (v : V), Form.eval₂ B p (nativeStripMoserPeriodOneGenerator ε a p) v = v.2)
    (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : S,
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s p)) :
    let F := nativeStripMoserComparisonCurves ε a A B hAsm hBsm hΔ hH hA hB hND
    Form.pullback (E := V) (fun p => F.eval ((⟨0,by simp⟩,p),⟨1,by simp⟩)) B = A := by
  letI : IsManifold 𝓘(ℝ,V) ∞ S := by infer_instance
  let F : NativeMoserComparisonCurves A B (nativeStripRelativePrimitive ε (B-A)) :=
    nativeStripMoserComparisonCurves ε a A B hAsm hBsm hΔ hH hA hB hND
  have hη := nativeStripRelativePrimitive_smooth ε (B-A) hΔ
  have hd := nativeStripRelativePrimitive_derivative ε hε (B-A) hΔ hΔcl h₀
  exact NativeMoserComparisonCurves.actual_zero_to_one_pullback (H := V) (M := S) F hAsm hAcl hBsm hη hd

end ActualStrip
end CannasHarness.Smooth.Ch30NativeMoser
