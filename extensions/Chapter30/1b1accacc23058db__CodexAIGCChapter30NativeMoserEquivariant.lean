import CannasHarness.CodexAIGCChapter30NativeMoserJointTime

/-! Circle equivariance and center fixing for the actual comparison
curves on the model strip, not for an assumed ambient collar. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Module ContinuousAlternatingMap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeConnectionComparison

namespace CannasHarness.Smooth.Ch30NativeMoser

local notation "T" => NativeMoserComparisonTime
local notation "J" => Set.Ioo (0:ℝ) 1
private def comparisonTimeOpen : Set T := {s : T | (s.val:ℝ) ∈ J}

private theorem comparisonInterior_subset : J ⊆ Set.Icc (0:ℝ) 1 :=
  fun _ ht => ⟨ht.1.le,ht.2.le⟩

private theorem comparison_eq_of_interior {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : T → X} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s : T, s.val ∈ J → f s = g s) (t : T) :
    f t = g t := by
  have him : (Subtype.val : T → ℝ) '' comparisonTimeOpen = J := by
    ext r
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hr
      exact ⟨⟨r,comparisonInterior_subset hr⟩,hr,rfl⟩
  have ht : t ∈ closure comparisonTimeOpen := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,him,
      closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact t.property
  exact (show EqOn f g comparisonTimeOpen from fun _ hx => h _ hx).closure hf hg ht

section Strip

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]
    [FiniteDimensional ℝ E]

local instance equivariantCylinderChart : ChartedSpace (E×ℝ) (Z×ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (Z×ℝ))

local instance equivariantCylinderManifold : IsManifold 𝓘(ℝ,E×ℝ) ∞ (Z×ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) Z ℝ

variable (ε : ℝ)
local notation "S" => NativeMoserStripType (Z := Z) ε
local notation "V" => E×ℝ
local notation "IV" => 𝓘(ℝ,E×ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)

variable (a : NativeCircleAction E Z)
    (A B : Form (E×ℝ) (NativeMoserStripType (Z := Z) ε) 2)
variable (hΔ : (B-A).IsSmooth)
variable (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : NativeMoserStripType (Z := Z) ε,
  nondegenerateTensor (show NativeAlt (E×ℝ) 2 from nativeAffineTwoForms A B s p))

include hΔ hND in
/-- On the actual time interior, translating a true solution yields
another true solution of the same equation, by the manifold chain rule. -/
theorem nativeStripMoserSolvedOn_translate_Ioo
    (hAi : (nativeMoserStripAction ε a).Invariant A) (hBi : (nativeMoserStripAction ε a).Invariant B) (g : Circle)
    {ζ : ℝ → S} (hζ : NativeMoserSolvedOn A B (nativeStripRelativePrimitive ε (B-A)) ζ J) :
    NativeMoserSolvedOn A B (nativeStripRelativePrimitive ε (B-A)) ((nativeMoserStripAction ε a).act g ∘ ζ) J := by
  intro t ht
  let u : T := ⟨t,comparisonInterior_subset ht⟩
  let p : S := ζ t
  let q : S := (nativeMoserStripAction ε a).act g p
  have hOld : (nativeMoserJointSection A B (nativeStripRelativePrimitive ε (B-A)) (t,p)).2 =
      nativeStripMoserVector ε A B hND u p :=
    nativeStripMoserJointSection_eq_pointwise ε A B hND u p
  have hNew : (nativeMoserJointSection A B (nativeStripRelativePrimitive ε (B-A)) (t,q)).2 =
      nativeStripMoserVector ε A B hND u q :=
    nativeStripMoserJointSection_eq_pointwise ε A B hND u q
  have hV : (nativeMoserStripAction ε a).translateD g p (nativeMoserJointSection A B (nativeStripRelativePrimitive ε (B-A)) (t,p)).2 =
      (nativeMoserJointSection A B (nativeStripRelativePrimitive ε (B-A)) (t,q)).2 := by
    rw [hOld,hNew]
    exact nativeStripMoserVector_equivariant ε a A B hΔ hAi hBi hND u g p
  have hAct : HasMFDerivAt IV IV ((nativeMoserStripAction ε a).act g) p ((nativeMoserStripAction ε a).translateD g p) :=
    ((((nativeMoserStripAction ε a).translate_smooth g) p).mdifferentiableAt (by simp)).hasMFDerivAt
  have hDer := HasMFDerivAt.comp (f := ζ) t hAct (hζ t ht).1
  refine ⟨?_,hND t u.property q⟩
  have hL : ((nativeMoserStripAction ε a).translateD g p).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserJointSection A B (nativeStripRelativePrimitive ε (B-A)) (t,p)).2) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserJointSection A B (nativeStripRelativePrimitive ε (B-A)) (t,q)).2 := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,_root_.map_smul,hV]
    rfl
  exact (congrArg (fun L : ℝ →L[ℝ] V =>
    HasMFDerivAt IR IV ((nativeMoserStripAction ε a).act g ∘ ζ) t L) hL).mp hDer

include hΔ hND in
/-- The actual central level makes the constant curve a true solution
on the entire physical time interior, without quotienting the tangent. -/
theorem nativeStripMoserSolvedOn_center_Ioo (hε : 0 < ε) (z : Z) :
    NativeMoserSolvedOn A B (nativeStripRelativePrimitive ε (B-A)) (fun _ => nativeStripZero ε hε z) J := by
  intro t ht
  let u : T := ⟨t,comparisonInterior_subset ht⟩
  let p : S := nativeStripZero ε hε z
  have h : (nativeMoserJointSection A B (nativeStripRelativePrimitive ε (B-A)) (t,p)).2 = 0 :=
    (nativeStripMoserJointSection_eq_pointwise ε A B hND u p).trans
      (nativeStripMoserVector_center ε hε A B hΔ hND u z)
  refine ⟨?_,hND t u.property p⟩
  have hL : (1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserJointSection A B (nativeStripRelativePrimitive ε (B-A)) (t,p)).2 = 0 := by
    rw [h]
    exact ContinuousLinearMap.smulRight_zero _
  exact (congrArg (fun L : ℝ →L[ℝ] V => HasMFDerivAt IR IV (fun _ => p) t L) hL).mpr
    (hasMFDerivAt_const (I := IR) (I' := IV) p t)

variable [CompactSpace Z] [T2Space Z]
variable (hAsm : A.IsSmooth) (hBsm : B.IsSmooth)
variable (hH : (nativeMoserStripAction ε a).Horizontal (B-A))
variable (hA : ∀ (p : NativeMoserStripType (Z := Z) ε) (v : E×ℝ), Form.eval₂ A p (nativeStripMoserPeriodOneGenerator ε a p) v = v.2)
variable (hB : ∀ (p : NativeMoserStripType (Z := Z) ε) (v : E×ℝ), Form.eval₂ B p (nativeStripMoserPeriodOneGenerator ε a p) v = v.2)


/-- The same actual strip flow is (S^1)-equivariant for each pair
of legal times, including the two endpoints. First compare genuine
solutions on the interior, then extend in both times by continuity. -/
theorem nativeStripMoserComparisonCurves_equivariant
    (hAi : (nativeMoserStripAction ε a).Invariant A) (hBi : (nativeMoserStripAction ε a).Invariant B) (g : Circle)
    (s t : T) (p : S) :
    let F := nativeStripMoserComparisonCurves ε a A B hAsm hBsm hΔ hH hA hB hND
    (nativeMoserStripAction ε a).act g (F.eval ((s,p),t)) = F.eval ((s,(nativeMoserStripAction ε a).act g p),t) := by
  letI : IsManifold IV ∞ S := by infer_instance
  let F := nativeStripMoserComparisonCurves ε a A B hAsm hBsm hΔ hH hA hB hND
  have hη := nativeStripRelativePrimitive_smooth ε (B-A) hΔ
  have hFc : Continuous F.eval := F.continuous_eval hAsm hBsm hη
  have hAct : Continuous ((nativeMoserStripAction ε a).act g) := ((nativeMoserStripAction ε a).translate_smooth g).continuous
  have hInner (r : T) (hr : r.val ∈ J) (v : T) (hv : v.val ∈ J) :
      (nativeMoserStripAction ε a).act g (F.eval ((r,p),v)) = F.eval ((r,(nativeMoserStripAction ε a).act g p),v) := by
    obtain ⟨K,ζ,_,_,hK,hζ,heζ⟩ := F.realizes (r,p)
    obtain ⟨L,ξ,_,_,hL,hξ,heξ⟩ := F.realizes (r,(nativeMoserStripAction ε a).act g p)
    have hζ' : NativeMoserSolvedOn A B (nativeStripRelativePrimitive ε (B-A)) ζ J :=
      hζ.mono (comparisonInterior_subset.trans hK)
    have hξ' : NativeMoserSolvedOn A B (nativeStripRelativePrimitive ε (B-A)) ξ J :=
      hξ.mono (comparisonInterior_subset.trans hL)
    have hs : ((nativeMoserStripAction ε a).act g ∘ ζ) r.val = ξ r.val := by
      change (nativeMoserStripAction ε a).act g (ζ r.val) = ξ r.val
      rw [heζ r,heξ r,F.initial (r,p),F.initial (r,(nativeMoserStripAction ε a).act g p)]
    have he := nativeMoserSolvedOn_eqOn (H := V) (M := S) A B (nativeStripRelativePrimitive ε (B-A)) hAsm hBsm hη
      isOpen_Ioo isPreconnected_Ioo
      (nativeStripMoserSolvedOn_translate_Ioo ε a A B hΔ hND hAi hBi g hζ') hξ' hr hs hv
    change (nativeMoserStripAction ε a).act g (ζ v.val) = ξ v.val at he
    simpa only [heζ v,heξ v] using he
  have hIn (r : T) (hr : r.val ∈ J) (v : T) :
      (nativeMoserStripAction ε a).act g (F.eval ((r,p),v)) = F.eval ((r,(nativeMoserStripAction ε a).act g p),v) :=
    comparison_eq_of_interior
      (hAct.comp (hFc.comp (continuous_const.prodMk continuous_id)))
      (hFc.comp (continuous_const.prodMk continuous_id)) (hInner r hr) v
  exact comparison_eq_of_interior
    (hAct.comp (hFc.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)))
    (hFc.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const))
    (fun r hr => hIn r hr t) s

/-- The old actual strip comparison fixes each point of the central
level at all pairs of legal times, not just its orbit in the quotient. -/
theorem nativeStripMoserComparisonCurves_fixes_center (hε : 0 < ε)
    (s t : T) (z : Z) :
    let F := nativeStripMoserComparisonCurves ε a A B hAsm hBsm hΔ hH hA hB hND
    F.eval ((s,nativeStripZero ε hε z),t) = nativeStripZero ε hε z := by
  letI : IsManifold IV ∞ S := by infer_instance
  let F := nativeStripMoserComparisonCurves ε a A B hAsm hBsm hΔ hH hA hB hND
  let p : S := nativeStripZero ε hε z
  have hη := nativeStripRelativePrimitive_smooth ε (B-A) hΔ
  have hFc : Continuous F.eval := F.continuous_eval hAsm hBsm hη
  have hInner (r : T) (hr : r.val ∈ J) (v : T) (hv : v.val ∈ J) :
      F.eval ((r,p),v) = p := by
    obtain ⟨K,ζ,_,_,hK,hζ,heζ⟩ := F.realizes (r,p)
    have hζ' : NativeMoserSolvedOn A B (nativeStripRelativePrimitive ε (B-A)) ζ J :=
      hζ.mono (comparisonInterior_subset.trans hK)
    have hs : ζ r.val = p := (heζ r).trans (F.initial (r,p))
    have he := nativeMoserSolvedOn_eqOn (H := V) (M := S) A B (nativeStripRelativePrimitive ε (B-A)) hAsm hBsm hη
      isOpen_Ioo isPreconnected_Ioo hζ'
      (nativeStripMoserSolvedOn_center_Ioo ε A B hΔ hND hε z) hr hs hv
    simpa only [heζ v] using he
  have hIn (r : T) (hr : r.val ∈ J) (v : T) : F.eval ((r,p),v) = p :=
    comparison_eq_of_interior
      (hFc.comp (continuous_const.prodMk continuous_id)) continuous_const (hInner r hr) v
  exact comparison_eq_of_interior
    (hFc.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const))
    continuous_const (fun r hr => hIn r hr t) s

end Strip
end CannasHarness.Smooth.Ch30NativeMoser
