import CannasHarness.CodexAIGCChapter30NativeCouplingMoment
import CannasHarness.CodexAIGCChapter30NativeDeRhamCurvatureDescent

/-! The actual time-slice pullback and unique quotient form in
Cannas p202:b003. This calculation is on the genuine cylinder;
it does not identify it with a neighborhood in the original manifold. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5800000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped ContDiff Manifold Topology
open Set Function ContinuousAlternatingMap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.Ch30NativeCouplingMoment

section Topology

variable {Z : Type*} [TopologicalSpace Z]

/-- The literal t-level of the second projection, with the topology
inherited from the actual product. -/
def nativeCouplingSliceHomeomorph (t : ℝ) :
    Z ≃ₜ {p : Z × ℝ // p.2 = t} where
  toFun z := ⟨(z,t),rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.property.symm)
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtype_val

/-- The actual inclusion of the level parametrized by Z into the
original product cylinder. -/
def nativeCouplingSlice (t : ℝ) (z : Z) : Z × ℝ := (z,t)

omit [TopologicalSpace Z] in
theorem nativeCouplingSlice_range (t : ℝ) :
    range (nativeCouplingSlice (Z := Z) t) = {p : Z × ℝ | p.2 = t} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    rfl
  · intro h
    exact ⟨p.1, Prod.ext rfl h.symm⟩

end Topology

section Geometry

variable {E F Z B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]
  [TopologicalSpace B] [ChartedSpace F B]

local instance sliceCylinderCharts : ChartedSpace (E × ℝ) (Z × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (Z × ℝ))

local instance sliceCylinderManifold : IsManifold 𝓘(ℝ,E × ℝ) ∞ (Z × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) Z ℝ

local notation "IZ" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,E × ℝ)

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
theorem nativeCouplingSlice_smooth (t : ℝ) :
    ContMDiff IZ IC ∞ (nativeCouplingSlice (Z := Z) t) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_id.prodMk contMDiff_const

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
theorem nativeCouplingSlice_mfderiv (t : ℝ) (z : Z) :
    (mfderiv IZ IC (nativeCouplingSlice (Z := Z) t) z : E →L[ℝ] (E × ℝ)) =
      ContinuousLinearMap.inl ℝ E ℝ := by
  have h := mfderiv_prod_left (I := IZ) (I' := 𝓘(ℝ,ℝ)) (x₀ := z) (y₀ := t)
  rw [← modelWithCornersSelf_prod] at h
  exact h

/-- The exact restriction of π*Ω−d(xα) to the actual level x=t.
Both time-direction terms disappear by the true inclusion derivative. -/
theorem nativeCouplingSlice_pullback (π : Z → B) (hπ : ContMDiff IZ IB ∞ π)
    (Ω : Form F B 2) (α : Form E Z 1) (hα : α.IsSmooth) (t : ℝ) :
    Form.pullback (E := E) (nativeCouplingSlice t) (nativeCouplingCylinderForm π Ω α) =
      Form.pullback (E := E) π Ω - t • α.exteriorDerivative := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro V
  let u : E := V 0
  let v : E := V 1
  have hv : (![u,v] : Fin 2 → E) = V := by
    funext i
    fin_cases i <;> rfl
  rw [← hv]
  let A := nativeCouplingCylinderForm π Ω α
  let D : E →L[ℝ] (E × ℝ) := mfderiv IZ IC (nativeCouplingSlice (Z := Z) t) z
  change A (z,t) (fun i => D (![u,v] i)) =
    (Form.pullback (E := E) π Ω z) ![u,v] - t * Form.eval₂ α.exteriorDerivative z u v
  have hvec : (fun i => D (![u,v] i)) = ![(u,0),(v,0)] := by
    funext i
    have hD : D = ContinuousLinearMap.inl ℝ E ℝ := nativeCouplingSlice_mfderiv t z
    rw [hD]
    fin_cases i <;> rfl
  rw [hvec]
  change Form.eval₂ (nativeCouplingCylinderForm π Ω α) (z,t) (u,0) (v,0) = _
  rw [nativeCouplingCylinder_eval π hπ Ω α hα]
  have he : (Form.pullback (E := E) π Ω z) ![u,v] =
      Form.eval₂ Ω (π z) ((mfderiv IZ IB π z : E →L[ℝ] F) u)
        ((mfderiv IZ IB π z : E →L[ℝ] F) v) := by
    let L : E →L[ℝ] F := mfderiv IZ IB π z
    have hL : (fun i => L (![u,v] i)) = ![L u,L v] := by
      funext i
      fin_cases i <;> rfl
    change Ω (π z) (fun i => L (![u,v] i)) = Ω (π z) ![L u,L v]
    rw [hL]
    rfl
  rw [he]
  change _ - t * _ + _ * 0 - _ * 0 = _
  ring

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem couplingPullback_sub_smul (π : Z → B) (Ω β : Form F B 2) (t : ℝ) :
    Form.pullback (E := E) π (Ω - t • β) =
      Form.pullback (E := E) π Ω - t • Form.pullback (E := E) π β := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

variable {a : NativeCircleAction E Z}

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
/-- On the actual level two points lie in the same circle orbit
if and only if the literal original principal projection identifies
their reductions. -/
theorem nativeCouplingSlice_sameOrbit (P : NativeCircleProjection (F := F) a B)
    (t : ℝ) (z w : Z) :
    P.proj z = P.proj w ↔
      ∃ g : Circle, (nativeCouplingCylinderAction a).act g (nativeCouplingSlice t z) =
        nativeCouplingSlice t w := by
  rw [P.sameFiber]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g,Prod.ext hg rfl⟩
  · rintro ⟨g,hg⟩
    exact ⟨g,congrArg Prod.fst hg⟩

/-- The actual descended curvature with the same scaling as the
connection used in the input cylinder. -/
def nativeCouplingScaledCurvature (P : NativeCircleProjection (F := F) a B)
    (θ : NativeCircleConnection a) (c : ℝ) : Form F B 2 :=
  c • P.descendedCurvature θ

theorem nativeCouplingScaledCurvature_pullback
    (P : NativeCircleProjection (F := F) a B) (θ : NativeCircleConnection a) (c : ℝ) :
    Form.pullback (E := E) P.proj (nativeCouplingScaledCurvature P θ c) =
      (c • θ.oneForm).exteriorDerivative := by
  rw [nativeExteriorDerivative_smul,← P.pullback_descendedCurvature θ]
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- Actual p202:b003 for any constant normalization of the
connection. The reduced form itself is Ω−tβ, not just its class. -/
theorem nativeCouplingSlice_pullback_affine
    (P : NativeCircleProjection (F := F) a B) (Ω : Form F B 2)
    (θ : NativeCircleConnection a) (c t : ℝ) :
    Form.pullback (E := E) (nativeCouplingSlice t)
        (nativeCouplingCylinderForm P.proj Ω (c • θ.oneForm)) =
      Form.pullback (E := E) P.proj (Ω - t • nativeCouplingScaledCurvature P θ c) := by
  rw [nativeCouplingSlice_pullback P.proj P.smooth Ω _ (nativeFormSmooth_smul c θ.smooth),
    couplingPullback_sub_smul, nativeCouplingScaledCurvature_pullback]

/-- The literal slice determines exactly one reduced two-form.
Injectivity is that of the genuine principal projection with its
true local section differentials. -/
theorem nativeCouplingSlice_quotientForm_iff
    (P : NativeCircleProjection (F := F) a B) (Ω η : Form F B 2)
    (θ : NativeCircleConnection a) (c t : ℝ) :
    Form.pullback (E := E) P.proj η =
        Form.pullback (E := E) (nativeCouplingSlice t)
          (nativeCouplingCylinderForm P.proj Ω (c • θ.oneForm)) ↔
      η = Ω - t • nativeCouplingScaledCurvature P θ c := by
  rw [nativeCouplingSlice_pullback_affine]
  exact P.pullback_injective.eq_iff

/-- In the source's exact period-one normalization, β is the
descended radian curvature divided by 2π. -/
theorem nativeCouplingSlice_book_uniqueForm
    (P : NativeCircleProjection (F := F) a B) (Ω : Form F B 2)
    (θ : NativeCircleConnection a) (t : ℝ) :
    ∃! η : Form F B 2,
      Form.pullback (E := E) P.proj η =
        Form.pullback (E := E) (nativeCouplingSlice t)
          (nativeCouplingCylinderForm P.proj Ω ((2*Real.pi : ℝ)⁻¹ • θ.oneForm)) := by
  let c : ℝ := (2*Real.pi : ℝ)⁻¹
  refine ⟨Ω - t • nativeCouplingScaledCurvature P θ c,?_,?_⟩
  · exact (nativeCouplingSlice_pullback_affine P Ω θ c t).symm
  · intro η h
    exact (nativeCouplingSlice_quotientForm_iff P Ω η θ c t).1 h

/-- A model slice also inherits nondegeneracy on its reduced base
from genuine nondegeneracy of the ambient coupling tensor along
that slice. The horizontal lift is constructed by subtracting
its actual normalized connection coefficient. -/
theorem nativeCouplingSlice_reduced_nondegenerate
    (P : NativeCircleProjection (F := F) a B) (Ω : Form F B 2)
    (θ : NativeCircleConnection a) (c t : ℝ)
    (hn : ∀ (z : Z) (U : E × ℝ),
      (∀ V : E × ℝ, Form.eval₂ (nativeCouplingCylinderForm P.proj Ω (c • θ.oneForm))
        (z,t) U V = 0) → U = 0) :
    (Ω - t • nativeCouplingScaledCurvature P θ c).IsNondegenerate := by
  intro b w hw
  let R := Ω - t • nativeCouplingScaledCurvature P θ c
  let z := P.sectionAt b b
  let u₀ := P.liftD b w
  let u := u₀ - (θ.covector z u₀) • a.generator z
  let σ := nativeCouplingCylinderForm P.proj Ω (c • θ.oneForm)
  let L := P.projD z
  have hb : P.proj z = b := P.section_point b
  have hgen : L (a.generator z) = 0 := P.vertical z
  have hLu : L u = w := by
    change L (u₀ - (θ.covector z u₀) • a.generator z) = w
    rw [_root_.map_sub,_root_.map_smul,hgen,smul_zero,sub_zero]
    exact P.lift_rightInverse b w
  have hθu : Form.eval₁ (c • θ.oneForm) z u = 0 := by
    change c * Form.eval₁ θ.oneForm z u = 0
    rw [← θ.covector_eval]
    change c * θ.covector z (u₀ - (θ.covector z u₀) • a.generator z) = 0
    rw [_root_.map_sub,_root_.map_smul,θ.covector_normalized,smul_eq_mul,mul_one,sub_self,mul_zero]
  have hσ : ∀ V : E × ℝ, Form.eval₂ σ (z,t) (u,0) V = 0 := by
    intro V
    have hsame : Form.eval₂ σ (z,t) (u,0) V = Form.eval₂ σ (z,t) (u,0) (V.1,0) := by
      have h₁ := nativeCouplingCylinder_eval P.proj P.smooth Ω _ (nativeFormSmooth_smul c θ.smooth)
        (z,t) (u,0) V
      have h₂ := nativeCouplingCylinder_eval P.proj P.smooth Ω _ (nativeFormSmooth_smul c θ.smooth)
        (z,t) (u,0) (V.1,0)
      change Form.eval₂ σ (z,t) (u,0) V = _ at h₁
      change Form.eval₂ σ (z,t) (u,0) (V.1,0) = _ at h₂
      rw [h₁,h₂]
      change _ - t * _ + Form.eval₁ (c • θ.oneForm) z u * V.2 - _ * 0 =
        _ - t * _ + Form.eval₁ (c • θ.oneForm) z u * 0 - _ * 0
      rw [hθu]
      ring
    rw [hsame]
    have he := congrArg (fun A : Form E Z 2 => Form.eval₂ A z u V.1)
      (nativeCouplingSlice_pullback_affine P Ω θ c t)
    let D : E →L[ℝ] (E × ℝ) := mfderiv IZ IC (nativeCouplingSlice (Z := Z) t) z
    have hD : D = ContinuousLinearMap.inl ℝ E ℝ := nativeCouplingSlice_mfderiv t z
    have hUV : (fun i => D (![u,V.1] i)) = ![(u,0),(V.1,0)] := by
      rw [hD]
      funext i
      fin_cases i <;> rfl
    have hLV : (fun i => L (![u,V.1] i)) = ![L u,L V.1] := by
      funext i
      fin_cases i <;> rfl
    change σ (z,t) (fun i => D (![u,V.1] i)) =
      R (P.proj z) (fun i => L (![u,V.1] i)) at he
    rw [hUV,hLV,hb,hLu] at he
    exact he.trans (hw (L V.1))
  have hu := congrArg Prod.fst (hn z (u,0) hσ)
  change u = 0 at hu
  have h0 : L u = 0 := hu.symm ▸ L.map_zero
  exact hLu.symm.trans h0

variable [IsManifold 𝓘(ℝ,F) ∞ B]

/-- If the initial reduced form is smooth and closed, the actual
slice descent is smooth and closed on the same base manifold. -/
theorem nativeCouplingSlice_reduced_smooth_d_zero
    (P : NativeCircleProjection (F := F) a B) (H : P.SectionsSmoothOnOpen)
    (Ω : Form F B 2) (hΩ : Ω.IsSmooth) (hdΩ : Ω.exteriorDerivative = 0)
    (θ : NativeCircleConnection a) (c t : ℝ) :
    (Ω - t • nativeCouplingScaledCurvature P θ c).IsSmooth ∧
      (Ω - t • nativeCouplingScaledCurvature P θ c).exteriorDerivative = 0 := by
  let β := nativeCouplingScaledCurvature P θ c
  have hβ : β.IsSmooth := nativeFormSmooth_smul c (P.descendedCurvature_isSmooth H θ)
  have hβd : β.exteriorDerivative = 0 := by
    change (c • P.descendedCurvature θ).exteriorDerivative = 0
    rw [nativeExteriorDerivative_smul,P.descendedCurvature_d_zero H θ,smul_zero]
  let A : nativeSmoothForms (E := F) (M := B) 2 := ⟨Ω,hΩ⟩
  let B₀ : nativeSmoothForms (E := F) (M := B) 2 := ⟨β,hβ⟩
  refine ⟨(A - t • B₀).property,?_⟩
  have H' := congrArg (fun C : nativeSmoothForms (E := F) (M := B) 3 => C.val)
    ((nativeSmoothD 2).map_sub A (t • B₀))
  change (Ω - t • β).exteriorDerivative =
    Ω.exteriorDerivative - (t • β).exteriorDerivative at H'
  rw [H',hdΩ,nativeExteriorDerivative_smul,hβd,smul_zero,sub_zero]

/-- On a genuinely nondegenerate cylinder slice the unique
descended form is an actual bundled symplectic form on B. -/
def nativeCouplingSlice_reducedSymplectic [FiniteDimensional ℝ F]
    (P : NativeCircleProjection (F := F) a B) (H : P.SectionsSmoothOnOpen)
    (Ω : SymplecticForm F B) (θ : NativeCircleConnection a) (c t : ℝ)
    (hn : ∀ (z : Z) (U : E × ℝ),
      (∀ V : E × ℝ, Form.eval₂ (nativeCouplingCylinderForm P.proj Ω.form (c • θ.oneForm))
        (z,t) U V = 0) → U = 0) : SymplecticForm F B := by
  have hΩd : Ω.form.exteriorDerivative = 0 := by
    funext b
    let d := chartAt F b
    change (extDerivWithin (Form.inChart Ω.form b) d.target (d b)).compContinuousLinearMap
      (mfderiv IB IB d b) = 0
    rw [Ω.isSymplectic.2.1 b (d b) (d.map_source (mem_chart_source F b))]
    rfl
  let R := Ω.form - t • nativeCouplingScaledCurvature P θ c
  have hs := nativeCouplingSlice_reduced_smooth_d_zero P H Ω.form Ω.isSymplectic.1 hΩd θ c t
  have hRclosed : R.IsClosed := by
    intro b y hy
    have hh := nativeExteriorDerivative_inChart R hs.1 b hy
    change Form.inChart (Ω.form - t • nativeCouplingScaledCurvature P θ c).exteriorDerivative b y = _ at hh
    rw [hs.2,nativeInChart_zero] at hh
    exact hh.symm
  exact ⟨R,hs.1,hRclosed,nativeCouplingSlice_reduced_nondegenerate P Ω.form θ c t hn⟩

end Geometry
end CannasHarness.Smooth.Ch30NativeCouplingMoment
