import CannasHarness.BookTangentSymplecticBundle
import CannasHarness.BookSymplecticReframedAtlas
import CannasHarness.BookCayleyFamily
import CannasHarness.CodexAIGCChapter13CompatibleSections

/-! # Compatible tangent fibers are genuinely locally trivial
Cannas §13.1, print p.74 / PDF82 b006. The total space is the actual
compatible subset of the ambient tangent hom bundle, with its subspace
topology. The homeomorphisms preserve the base. We use the stock hom
trivialization on an overlap and conjugate through the verified smooth
frame change, not an illicit MemTrivializationAtlas instance for the
normalized frame. This establishes topological local triviality; a
separate smooth structure on the model compatible locus is not asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Set Topology
open scoped Bundle Manifold ContDiff CannasHarness.Smooth.BookTangentSymplecticBundle
namespace CannasHarness.Smooth.BookCompatibleFiberLocalTriviality

open Ch13Sections Ch13Bundle BookTangentSymplecticBundle BookCompatibleFiberCayley
  BookCayleyFamily BookSymplecticReframedAtlas BookSymplecticFrameGluing
  BookSymplecticLocalGauge BookTwoFormLinearClassification

section General

variable {X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A literal restriction of a registered trivialization to a subset
of its base, with unchanged source and target topologies. -/
private def trivializationOver {F : Type*} [TopologicalSpace F] {p : X → Y}
    (e : Trivialization F p) (U : Set Y) (hU : U ⊆ e.baseSet) :
    ↥(p ⁻¹' U) ≃ₜ (↥U × F) := by
  letI : Nonempty (↥U → F → ↥(p ⁻¹' U)) := ⟨fun q v =>
    ⟨e.toOpenPartialHomeomorph.symm (q.val,v), by
      change p (e.toOpenPartialHomeomorph.symm (q.val,v)) ∈ U
      rw [e.proj_symm_apply' (hU q.property)]
      exact q.property⟩⟩
  let T := e.restrictPreimage' U
  have hb : T.baseSet = univ := by
    apply eq_univ_of_forall
    intro q
    exact hU q.property
  exact T.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv
    (by rw [T.source_eq,hb,preimage_univ]) (by rw [T.target_eq,hb,univ_prod_univ])

private theorem trivializationOver_apply {F : Type*} [TopologicalSpace F] {p : X → Y}
    (e : Trivialization F p) (U : Set Y) (hU : U ⊆ e.baseSet) (z : ↥(p ⁻¹' U)) :
    trivializationOver e U hU z = (⟨p z.val,z.property⟩,(e z.val).2) := rfl

private theorem conjugation_undo (L : V ≃L[ℝ] V) (J : Operator V) :
    conjugation L.symm (conjugation L J) = J := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [conjugation_apply, ContinuousLinearEquiv.symm_symm, L.symm_apply_apply]

/-- Pointwise conjugation by a family with both coordinate directions
continuous gives a genuine homeomorphism over the same base. -/
private def conjugationProduct (L : X → V ≃L[ℝ] V)
    (hL : Continuous (fun x => (L x : Operator V)))
    (hI : Continuous (fun x => ((L x).symm : Operator V))) :
    (X × Operator V) ≃ₜ (X × Operator V) where
  toFun z := (z.1,conjugation (L z.1) z.2)
  invFun z := (z.1,conjugation (L z.1).symm z.2)
  left_inv z := Prod.ext rfl (conjugation_undo (L z.1) z.2)
  right_inv z := Prod.ext rfl (conjugation_undo (L z.1).symm z.2)
  continuous_toFun := continuous_fst.prodMk
    ((hL.comp continuous_fst).clm_comp (continuous_snd.clm_comp (hI.comp continuous_fst)))
  continuous_invFun := continuous_fst.prodMk
    ((hI.comp continuous_fst).clm_comp (continuous_snd.clm_comp (hL.comp continuous_fst)))

private def exchangeRestrictions (p q : X → Prop) :
    {x : {y // p y} // q x.val} ≃ₜ {x : {y // q y} // p x.val} where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

private def productRestriction (p : Y → Prop) :
    {z : X × Y // p z.2} ≃ₜ (X × {y : Y // p y}) where
  toFun z := (z.val.1,⟨z.val.2,z.property⟩)
  invFun z := ⟨(z.1,z.2.val),z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk continuous_snd.subtype_val).subtype_mk _

/-- This is an honest transport of all three compatibility clauses, for
the identical symplectic pairing pulled back under an equivalence. -/
private theorem compatible_conjugation_iff (L : V ≃L[ℝ] V) (J : Operator V)
    (W W' : Pairing V) (hW : ∀ u v, W' (L u) (L v) = W u v) :
    conjugation L J ∈ compatibleSet W' ↔ J ∈ compatibleSet W := by
  let K := conjugation L J
  have hk (u : V) : K (L u) = L (J u) := by
    rw [show K = conjugation L J from rfl, conjugation_apply,L.symm_apply_apply]
  have hL (u : V) (hu : u ≠ 0) : L u ≠ 0 :=
    fun h => hu (L.injective (h.trans L.map_zero.symm))
  constructor
  · intro h
    change K ∈ compatibleSet W' at h
    refine ⟨?_,?_,?_⟩
    · intro u
      apply L.injective
      have hSq := h.1 (L u)
      simpa only [hk,map_neg] using hSq
    · intro u v
      have hSym := h.2.1 (L u) (L v)
      simpa only [hk,hW] using hSym
    · intro u hu
      have hPos := h.2.2 (L u) (hL u hu)
      simpa only [hk,hW] using hPos
  · intro h
    change K ∈ compatibleSet W'
    refine ⟨?_,?_,?_⟩
    · intro u
      obtain ⟨v,rfl⟩ := L.surjective u
      rw [hk,hk,h.1,map_neg]
    · intro u v
      obtain ⟨a,rfl⟩ := L.surjective u
      obtain ⟨b,rfl⟩ := L.surjective v
      rw [hk,hk,hW,hW]
      exact h.2.1 a b
    · intro u hu
      obtain ⟨v,rfl⟩ := L.surjective u
      rw [hk,hW]
      exact h.2.2 v (fun hv => hu ((congrArg L hv).trans L.map_zero))

end General

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)

abbrev CompatibleOver (w : SymplecticForm E M) (U : Set M) :=
  {z : ↥(ch13CompatibleTotal w) // z.val.proj ∈ U}

private abbrev EndOver (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set M) [ChartedSpace E M] :=
  {z : TangentEndBundle E M // z.proj ∈ U}

private abbrev stockTangent (a : M) : Trivialization E (π E (TangentSpace (M := M) IE)) :=
  trivializationAt E (TangentSpace (M := M) IE) a

private def stockHom (a : M) :
    Trivialization (Operator E) (π (Operator E)
      (fun q : M => TangentSpace (M := M) IE q →L[ℝ] TangentSpace (M := M) IE q)) :=
  trivializationAt (Operator E) (fun q : M => TangentSpace (M := M) IE q →L[ℝ] TangentSpace (M := M) IE q) a

private def frameOverlap (a : M) (f : SmoothBundleFrame (E := E) (F := E) (TangentSpace (M := M) IE)) :
    Set M :=
  (stockTangent (E := E) a).baseSet ∩ f.chart.baseSet

omit [FiniteDimensional ℝ E] in
private theorem frameOverlap_in_stockHom (a : M)
    (f : SmoothBundleFrame (E := E) (F := E) (TangentSpace (M := M) IE)) :
    frameOverlap a f ⊆ (stockHom (E := E) a).baseSet := by
  intro q hq
  rw [stockHom,hom_trivializationAt_baseSet]
  exact ⟨hq.1,hq.1⟩

private def reframe (a : M) (f : SmoothBundleFrame (E := E) (F := E) (TangentSpace (M := M) IE))
    (q : ↥(frameOverlap a f)) : E ≃L[ℝ] E := by
  letI := f.linear
  exact (stockTangent (E := E) a).coordChangeL ℝ f.chart q

private def reframedOver (a : M)
    (f : SmoothBundleFrame (E := E) (F := E) (TangentSpace (M := M) IE)) :
    EndOver E (frameOverlap a f) ≃ₜ (↥(frameOverlap a f) × Operator E) := by
  letI := f.linear
  let Φ := reframe a f
  have hΦ : Continuous (fun q : ↥(frameOverlap a f) => (Φ q : Operator E)) := by
    change Continuous
      ((fun x : M => ((stockTangent (E := E) a).coordChangeL ℝ f.chart x : Operator E)) ∘ Subtype.val)
    exact (f.fromAtlas a).continuousOn.comp_continuous continuous_subtype_val
      (fun q : ↥(frameOverlap a f) => q.property)
  have hI : Continuous (fun q : ↥(frameOverlap a f) =>
      (f.chart.coordChangeL ℝ (stockTangent (E := E) a) q : Operator E)) :=
    (f.toAtlas a).continuousOn.comp_continuous continuous_subtype_val
      (fun q : ↥(frameOverlap a f) => ⟨q.property.2,q.property.1⟩)
  have hΦI : Continuous (fun q : ↥(frameOverlap a f) => ((Φ q).symm : Operator E)) := by
    apply hI.congr
    intro q
    exact congrArg (fun K : E ≃L[ℝ] E => (K : Operator E))
      ((stockTangent (E := E) a).symm_coordChangeL f.chart (R := ℝ) q.property.symm).symm
  exact (trivializationOver (stockHom (E := E) a) _ (frameOverlap_in_stockHom a f)).trans
    (conjugationProduct Φ hΦ hΦI)

private def fixedFrameEquiv (a : M)
    (f : SmoothBundleFrame (E := E) (F := E) (TangentSpace (M := M) IE))
    (q : ↥(frameOverlap a f)) : E ≃L[ℝ] E := by
  letI := f.linear
  exact f.chart.continuousLinearEquivAt ℝ q q.property.2

omit [FiniteDimensional ℝ E] in
private theorem reframedOver_second (a : M)
    (f : SmoothBundleFrame (E := E) (F := E) (TangentSpace (M := M) IE))
    (z : EndOver E (frameOverlap a f)) :
    (reframedOver a f z).2 =
      conjugation (fixedFrameEquiv a f ⟨z.val.proj,z.property⟩) (show Operator E from z.val.snd) := by
  letI := f.linear
  let q : ↥(frameOverlap a f) := ⟨z.val.proj,z.property⟩
  let e := stockTangent (E := E) a
  letI : e.IsLinear ℝ := inferInstanceAs ((stockTangent (E := E) a).IsLinear ℝ)
  let Dnative : TangentSpace (M := M) IE (q : M) ≃L[ℝ] E :=
    e.continuousLinearEquivAt ℝ q q.property.1
  let D : E ≃L[ℝ] E := Dnative
  let S := fixedFrameEquiv a f q
  let R := reframe a f q
  let J : Operator E := z.val.snd
  have hR : (R : Operator E) =
      (f.chart.continuousLinearMapAt ℝ q).comp (e.symmL ℝ q) :=
    coordChangeL_eq_comp (TangentSpace (M := M) IE) e f.chart q.property
  have hS : (S : Operator E) = f.chart.continuousLinearMapAt ℝ q :=
    f.chart.coe_continuousLinearEquivAt_eq' q.property.2
  have hRD : D.trans R = S := by
    apply ContinuousLinearEquiv.ext
    funext v
    change (R : Operator E) (D v) = (S : Operator E) v
    let vt : TangentSpace (M := M) IE (q : M) := v
    have hDv : e.symmL ℝ q (D v) = vt := by
      change Dnative.symm (Dnative vt) = vt
      exact Dnative.symm_apply_apply vt
    calc
      (R : Operator E) (D v) =
          (f.chart.continuousLinearMapAt ℝ q) (e.symmL ℝ q (D v)) :=
        DFunLike.congr_fun hR (D v)
      _ = (f.chart.continuousLinearMapAt ℝ q) vt :=
        congrArg (f.chart.continuousLinearMapAt ℝ q) hDv
      _ = (S : Operator E) v := (DFunLike.congr_fun hS v).symm
  have hStock : (stockHom (E := E) a z.val).2 = conjugation D J := by
    rw [stockHom,hom_trivializationAt_apply]
    change ContinuousLinearMap.inCoordinates E (TangentSpace (M := M) IE)
      E (TangentSpace (M := M) IE) a (q : M) a (q : M) z.val.snd =
        (D : Operator E).comp (J.comp (D.symm : Operator E))
    exact ContinuousLinearMap.inCoordinates_eq (σ := RingHom.id ℝ)
      (ϕ := z.val.snd) q.property.1 q.property.1
  let T := trivializationOver (stockHom (E := E) a) _ (frameOverlap_in_stockHom a f)
  have hT : T z = (q,(stockHom (E := E) a z.val).2) :=
    trivializationOver_apply (stockHom (E := E) a) _ (frameOverlap_in_stockHom a f) z
  change conjugation (reframe a f (T z).1) (T z).2 = conjugation S J
  rw [hT,hStock]
  change conjugation (D.trans R) J = conjugation S J
  rw [hRD]

omit [FiniteDimensional ℝ E] in
private theorem reframedOver_first (a : M)
    (f : SmoothBundleFrame (E := E) (F := E) (TangentSpace (M := M) IE))
    (z : EndOver E (frameOverlap a f)) :
    ((reframedOver a f z).1 : M) = z.val.proj := by
  let T := trivializationOver (stockHom (E := E) a) _ (frameOverlap_in_stockHom a f)
  change ((T z).1 : M) = z.val.proj
  exact congrArg (fun q : ↥(frameOverlap a f) × Operator E => (q.1 : M))
    (trivializationOver_apply (stockHom (E := E) a) _ (frameOverlap_in_stockHom a f) z)

private theorem frame_normalized_membership (w : SymplecticForm E M) (std : TwoForm E)
    (a : M) (f : SmoothBundleFrame (E := E) (F := E) (TangentSpace (M := M) IE))
    (hNorm : letI := f.linear
      ∀ x ∈ f.chart.baseSet, w.form x = std.compContinuousLinearMap (f.chart.continuousLinearMapAt ℝ x))
    (z : EndOver E (frameOverlap a f)) :
    z.val ∈ ch13CompatibleTotal w ↔ (reframedOver a f z).2 ∈ compatibleSet (asBilinear std) := by
  letI := f.linear
  let q : ↥(frameOverlap a f) := ⟨z.val.proj,z.property⟩
  let S := fixedFrameEquiv a f q
  let W : TwoForm E := w.form q
  let J : Operator E := z.val.snd
  have hS : (S : Operator E) = f.chart.continuousLinearMapAt ℝ q :=
    f.chart.coe_continuousLinearEquivAt_eq' q.property.2
  have hForm : W = std.compContinuousLinearMap (S : Operator E) := by
    rw [hS]
    exact hNorm q q.property.2
  have hPair (u v : E) : asBilinear std (S u) (S v) = asBilinear W u v := by
    rw [asBilinear_apply,asBilinear_apply,hForm,ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [reframedOver_second]
  change J ∈ CompatibleFiber w q ↔ conjugation S J ∈ compatibleSet (asBilinear std)
  rw [← bookCompatibleFiber_eq w (q : M)]
  exact (compatible_conjugation_iff S J (asBilinear W) (asBilinear std) hPair).symm

/-- A normalization of the actual tangent form gives a local chart of
the compatible subset, over the intersection with the stock chart. -/
def compatibleOverHomeomorph (w : SymplecticForm E M) (std : TwoForm E) (a : M)
    (f : SmoothBundleFrame (E := E) (F := E) (TangentSpace (M := M) IE))
    (hNorm : letI := f.linear
      ∀ x ∈ f.chart.baseSet, w.form x = std.compContinuousLinearMap (f.chart.continuousLinearMapAt ℝ x)) :
    CompatibleOver w (frameOverlap a f) ≃ₜ
      (↥(frameOverlap a f) × ↥(compatibleSet (asBilinear std))) :=
  (exchangeRestrictions _ _).trans
    (((reframedOver a f).subtype (frame_normalized_membership w std a f hNorm)).trans
      (productRestriction _))

theorem compatibleOverHomeomorph_first (w : SymplecticForm E M) (std : TwoForm E) (a : M)
    (f : SmoothBundleFrame (E := E) (F := E) (TangentSpace (M := M) IE))
    (hNorm : letI := f.linear
      ∀ x ∈ f.chart.baseSet, w.form x = std.compContinuousLinearMap (f.chart.continuousLinearMapAt ℝ x))
    (z : CompatibleOver w (frameOverlap a f)) :
    ((compatibleOverHomeomorph w std a f hNorm z).1 : M) = z.val.val.proj := by
  change (((reframedOver a f) ⟨z.val.val,z.property⟩).1 : M) = z.val.val.proj
  exact reframedOver_first a f ⟨z.val.val,z.property⟩

/-- Literal §13.1 local trivializations with any fixed nondegenerate
alternating model, with the actual compatible total-space topology. -/
theorem compatibleFiberLocalTrivialAt (w : SymplecticForm E M) (std : TwoForm E)
    (hStd : ∀ u, (∀ v, std ![u,v] = 0) → u = 0) (a : M) :
    ∃ U : Set M, IsOpen U ∧ a ∈ U ∧
      ∃ e : CompatibleOver w U ≃ₜ (↥U × ↥(compatibleSet (asBilinear std))),
        ∀ z, ((e z).1 : M) = z.val.val.proj := by
  let W := tangentSymplecticBundle w.form w.isSymplectic.1 w.isSymplectic.2.2
  have ha := mem_baseSet_trivializationAt E (TangentSpace (M := M) IE) a
  obtain ⟨L,hL⟩ := twoForm_linear_isometry
    (formInTrivialization (F := E) (TangentSpace (M := M) IE) W.form a a) std
    (originalChartForm_nondegenerate (TangentSpace (M := M) IE) W a a ha) hStd
  obtain ⟨f,hf,hNorm⟩ := exists_normalized_frame (TangentSpace (M := M) IE) W std a L hL
  let U := frameOverlap a f
  have hU : IsOpen U := (stockTangent (E := E) a).open_baseSet.inter f.chart.open_baseSet
  exact ⟨U,hU,⟨ha,hf⟩,compatibleOverHomeomorph w std a f hNorm,
    compatibleOverHomeomorph_first w std a f hNorm⟩

/-- The model can be taken from the actual form in the center's tangent
trivialization. Thus no reference symplectic model is an extra hypothesis
of local triviality. -/
theorem compatibleFiberLocalTrivialAt_intrinsic (w : SymplecticForm E M) (a : M) :
    ∃ std : TwoForm E, (∀ u, (∀ v, std ![u,v] = 0) → u = 0) ∧
      ∃ U : Set M, IsOpen U ∧ a ∈ U ∧
        ∃ e : CompatibleOver w U ≃ₜ (↥U × ↥(compatibleSet (asBilinear std))),
          ∀ z, ((e z).1 : M) = z.val.val.proj := by
  let W := tangentSymplecticBundle w.form w.isSymplectic.1 w.isSymplectic.2.2
  let std := formInTrivialization (F := E) (TangentSpace (M := M) IE) W.form a a
  have ha := mem_baseSet_trivializationAt E (TangentSpace (M := M) IE) a
  have hStd : ∀ u, (∀ v, std ![u,v] = 0) → u = 0 :=
    originalChartForm_nondegenerate (TangentSpace (M := M) IE) W a a ha
  exact ⟨std,hStd,compatibleFiberLocalTrivialAt w std hStd a⟩

/-- On a nonempty base, all local charts can share one actual model
fiber, chosen from the given tangent symplectic form. -/
theorem compatibleFiberLocallyTrivial [Nonempty M] (w : SymplecticForm E M) :
    ∃ std : TwoForm E, (∀ u, (∀ v, std ![u,v] = 0) → u = 0) ∧
      ∀ a : M, ∃ U : Set M, IsOpen U ∧ a ∈ U ∧
        ∃ e : CompatibleOver w U ≃ₜ (↥U × ↥(compatibleSet (asBilinear std))),
          ∀ z, ((e z).1 : M) = z.val.val.proj := by
  obtain ⟨std,hStd,_⟩ := compatibleFiberLocalTrivialAt_intrinsic w (Classical.choice ‹Nonempty M›)
  exact ⟨std,hStd,compatibleFiberLocalTrivialAt w std hStd⟩

end CannasHarness.Smooth.BookCompatibleFiberLocalTriviality
