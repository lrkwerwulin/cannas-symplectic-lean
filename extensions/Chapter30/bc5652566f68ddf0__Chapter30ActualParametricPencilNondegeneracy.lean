import CannasHarness.Chapter30ActualHorizontalCouplingDifference
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Topology.Instances.Matrix

/-! Parametric genuine open nondegenerate locus for the actual
native affine two-form pencil and one common compact product strip.
Narrow determinant/chart support adapts the checked original
single-form test (historical uniform strip source SHA 5b458041...),
not a duplicate original result. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold Module ContinuousAlternatingMap Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

section Openness
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)
local notation "Alt2" => (E [⋀^Fin 2]→L[ℝ] ℝ)

def actualNativeLeftNondegenerate (A : Alt2) : Prop :=
  ∀ u : E, (∀ v : E, A ![u,v] = 0) → u = 0

private def detBilin (A : Alt2) : LinearMap.BilinForm ℝ E :=
  let l := ContinuousLinearMap.coeLM ℝ (M := E) (N₃ := ℝ)
  let C := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  l.comp (C.symm.toLinearEquiv.toLinearMap.comp A.curryLeft.toLinearMap)

omit [FiniteDimensional ℝ E] in
private theorem detBilin_eval (A : Alt2) (u v : E) :
    detBilin A u v = A ![u,v] := by
  let C := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  have h := congrArg (fun f : (E [⋀^Fin 1]→L[ℝ] ℝ) => f ![v]) (C.apply_symm_apply (A.curryLeft u))
  change detBilin A u v = A.curryLeft u ![v] at h
  exact h

private theorem detBilin_nondegenerate (A : Alt2) :
    (detBilin A).Nondegenerate ↔ actualNativeLeftNondegenerate A := by
  constructor
  · intro h u hu
    apply h.1 u
    intro v
    rw [detBilin_eval]
    exact hu v
  · intro h
    refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft ?_
    intro u hu
    apply h u
    intro v
    rw [← detBilin_eval]
    exact hu v

omit [FiniteDimensional ℝ E] in
private theorem chart_actualNativeLeftNondegenerate (A : Form E M 2) (p : M) (y : E)
    (hy : y ∈ (chartAt E p).target) :
    actualNativeLeftNondegenerate (Form.inChart A p y) ↔
    actualNativeLeftNondegenerate (show Alt2 from A ((chartAt E p).symm y)) := by
  let e := (chartAt E p).symm
  let L := ((mdifferentiable_chart (I := IM) p).symm.mfderiv hy)
  have hEval (u v : E) : Form.inChart A p y ![u,v] = A (e y) ![L u,L v] := by
    unfold Form.inChart Form.pullback
    change A (e y) ((L : E → E) ∘ ![u,v]) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  constructor
  · intro h u hu
    obtain ⟨a, rfl⟩ := L.surjective u
    have h0 : a = 0 := h a (fun b => (hEval a b).trans (hu (L b)))
    rw [h0,_root_.map_zero]
  · intro h u hu
    apply L.injective
    rw [_root_.map_zero]
    apply h (L u)
    intro v
    obtain ⟨t,rfl⟩ := L.surjective v
    exact (hEval u t).symm.trans (hu t)

/-- The pencil coefficient operations are the genuine native tensor
affine combination, not an arbitrary family of certificates. -/
def actualNativeCouplingAffine (A B : Form E M 2) (t : ℝ) : Form E M 2 :=
  (1-t) • A+t • B

private theorem actual_alt_two_nondegenerate_isOpen :
    IsOpen {C₀ : Alt2 | actualNativeLeftNondegenerate C₀} := by
  classical
  let b := Module.finBasis ℝ E
  let K : Alt2 → Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
    fun C i j => C ![b i,b j]
  have hK : Continuous K := continuous_pi fun i => continuous_pi fun j =>
    (apply ℝ E ℝ ![b i,b j]).continuous
  have hC (C : Alt2) : (K C).det≠0 ↔ actualNativeLeftNondegenerate C := by
    have hs : LinearMap.BilinForm.toMatrix b (detBilin C)=K C := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply,detBilin_eval]
    rw [← hs,← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero,detBilin_nondegenerate]
  have hSet : {C : Alt2 | actualNativeLeftNondegenerate C} =
      (fun C => (K C).det) ⁻¹' ({0}ᶜ : Set ℝ) := by
    ext C
    exact (hC C).symm
  rw [hSet]
  exact isClosed_singleton.isOpen_compl.preimage hK.matrix_det

/-- Genuine jointly open nondegenerate locus of the affine pencil,
using actual native inverse chart tangent equivalences. -/
theorem actual_native_affine_pencil_nondegenerate_isOpen
    (A B : Form E M 2) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    IsOpen {q : ℝ×M | actualNativeLeftNondegenerate
      (show Alt2 from actualNativeCouplingAffine A B q.1 q.2)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨s,p⟩ hp
  let c := chartAt E p
  let K : ℝ×E→Alt2 := fun z => (1-z.1) • Form.inChart A p z.2+z.1 • Form.inChart B p z.2
  have hSrc : p∈c.source := mem_chart_source E p
  have hTar : c p∈c.target := c.map_source hSrc
  have hSnd : ContinuousAt (Prod.snd : ℝ×E→E) (s,c p) := continuous_snd.continuousAt
  have hA₀ : ContinuousAt (Form.inChart A p) (c p) :=
    (hA p).continuousOn.continuousAt (c.open_target.mem_nhds hTar)
  have hB₀ : ContinuousAt (Form.inChart B p) (c p) :=
    (hB p).continuousOn.continuousAt (c.open_target.mem_nhds hTar)
  have hA₁ : ContinuousAt (fun z : ℝ×E => Form.inChart A p z.2) (s,c p) :=
    ContinuousAt.comp (f:=(Prod.snd : ℝ×E→E)) (x:=(s,c p)) hA₀ hSnd
  have hB₁ : ContinuousAt (fun z : ℝ×E => Form.inChart B p z.2) (s,c p) :=
    ContinuousAt.comp (f:=(Prod.snd : ℝ×E→E)) (x:=(s,c p)) hB₀ hSnd
  have hK : ContinuousAt K (s,c p) :=
    ((continuous_const.sub continuous_fst).continuousAt.smul hA₁).add
      (continuous_fst.continuousAt.smul hB₁)
  have hEq (t : ℝ) (y : E) :
      Form.inChart (actualNativeCouplingAffine A B t) p y=K (t,y) := by
    ext v
    rfl
  have hP : actualNativeLeftNondegenerate (K (s,c p)) := by
    rw [← hEq]
    apply (chart_actualNativeLeftNondegenerate (actualNativeCouplingAffine A B s) p _ hTar).mpr
    have he : (show Alt2 from actualNativeCouplingAffine A B s (c.symm (c p))) =
        (show Alt2 from actualNativeCouplingAffine A B s p) :=
      congrArg (fun y : M => (show Alt2 from actualNativeCouplingAffine A B s y)) (c.left_inv hSrc)
    rw [he]
    exact hp
  have hn : ∀ᶠ z in 𝓝 (s,c p), actualNativeLeftNondegenerate (K z) :=
    hK.tendsto (actual_alt_two_nondegenerate_isOpen.mem_nhds hP)
  let L : ℝ×M→ℝ×E := fun q => (q.1,c q.2)
  have hL : ContinuousAt L (s,p) := continuous_fst.continuousAt.prodMk
    ((c.continuousOn.continuousAt (c.open_source.mem_nhds hSrc)).comp continuous_snd.continuousAt)
  filter_upwards [continuous_snd.continuousAt.tendsto (c.open_source.mem_nhds hSrc),
    hL.tendsto.eventually hn] with q hq hk
  have hT := c.map_source hq
  have hh : actualNativeLeftNondegenerate (Form.inChart (actualNativeCouplingAffine A B q.1) p (c q.2)) :=
    (hEq q.1 (c q.2)).symm ▸ hk
  have hh' := (chart_actualNativeLeftNondegenerate (actualNativeCouplingAffine A B q.1) p _ hT).mp hh
  have hV : (show Alt2 from actualNativeCouplingAffine A B q.1 (c.symm (c q.2))) =
      (show Alt2 from actualNativeCouplingAffine A B q.1 q.2) :=
    congrArg (fun y : M => (show Alt2 from actualNativeCouplingAffine A B q.1 y)) (c.left_inv hq)
  exact hV ▸ hh'
end Openness

section CompactStrip
variable {F Z : Type*} {δ : ℝ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z]
local notation "A0" => nativeMomentInterval δ
local notation "N" => Z×A0
local notation "Alt2" => ((F×ℝ) [⋀^Fin 2]→L[ℝ] ℝ)

local instance (priority := 10) actualPencilProductChart : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ A0
local instance actualPencilProductManifold : IsManifold 𝓘(ℝ,F×ℝ) ∞ N := by
  have h : IsManifold (ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,ℝ)) ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

/-- One actual positive width works simultaneously for the compact
whole original zero presentation and the buffered full time
interval. The ambient M need not be compact. -/
theorem actual_native_affine_pencil_uniform_zero_strip
    (A B : Form (F×ℝ) N 2) (hA : A.IsSmooth) (hB : B.IsSmooth)
    (t₀ : A0) (h0 : (t₀:ℝ)=0)
    (hND : ∀ s∈Icc (-1:ℝ) 2, ∀ z : Z, actualNativeLeftNondegenerate
      (show Alt2 from actualNativeCouplingAffine A B s (z,t₀))) :
    ∃ ε : ℝ, 0<ε ∧ ε<δ ∧ ∀ s∈Icc (-1:ℝ) 2, ∀ p : N, |(p.2:ℝ)|<ε →
      actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine A B s p) := by
  let S : Set (ℝ×N) := {q | actualNativeLeftNondegenerate
    (show Alt2 from actualNativeCouplingAffine A B q.1 q.2)}
  let g : (ℝ×Z)×A0→ℝ×N := fun q => (q.1.1,(q.1.2,q.2))
  have hg : Continuous g := (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  let K : Set (ℝ×Z) := Icc (-1:ℝ) 2 ×ˢ univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hO : IsOpen (g ⁻¹' S) := (actual_native_affine_pencil_nondegenerate_isOpen A B hA hB).preimage hg
  have hSub : K ×ˢ {t₀}⊆g ⁻¹' S := by
    rintro ⟨⟨s,z⟩,t⟩ h
    have ht : t=t₀ := Set.mem_singleton_iff.mp h.2
    rw [ht]
    exact hND s h.1.1 z
  obtain ⟨U,V,_hU,hV,hKU,htV,hProd⟩ :=
    generalized_tube_lemma hK isCompact_singleton hO hSub
  have h0V : (0:ℝ)∈(Subtype.val : A0→ℝ) '' V := ⟨t₀,htV (mem_singleton t₀),h0⟩
  have hV' : IsOpen ((Subtype.val : A0→ℝ) '' V) := (nativeMomentInterval δ).2.isOpenMap_subtype_val _ hV
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (hV'.mem_nhds h0V)
  have hδ : 0<δ := h0 ▸ t₀.2.2
  let ε := min r δ/2
  have hε : 0<ε := by dsimp [ε]; positivity
  have hεδ : ε<δ := by dsimp [ε]; linarith [min_le_right r δ]
  have hεr : ε<r := by dsimp [ε]; linarith [min_le_left r δ]
  refine ⟨ε,hε,hεδ,?_⟩
  intro s hs p hp
  have hb : (p.2:ℝ)∈ball (0:ℝ) r := by
    change dist (p.2:ℝ) 0<r
    rw [Real.dist_eq,sub_zero]
    exact hp.trans hεr
  obtain ⟨v,hv,hvp⟩ := hrV hb
  have hpV : p.2∈V := Subtype.ext hvp ▸ hv
  have hUV : ((s,p.1),p.2)∈U ×ˢ V := ⟨hKU ⟨hs,mem_univ _⟩,hpV⟩
  exact hProd hUV
end CompactStrip

#print axioms actual_native_affine_pencil_nondegenerate_isOpen
#print axioms actual_native_affine_pencil_uniform_zero_strip
end CannasHarness.Smooth.Ch30ActualCircleCoupling
