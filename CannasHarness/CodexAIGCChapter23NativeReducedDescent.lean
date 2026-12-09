import CannasHarness.CodexAIGCChapter23NativeQuotientDifferential

/-! Cannas da Silva §23.3 PDF153:b004: the native quotient has actual
smooth local identity sections. Pointwise descended forms are consistent
across representatives, have exact pullback, and agree with the local
section pullbacks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch23ProperSlice
open Ch23MomentImage

section Sections
variable {D G E X H : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
  [MulAction G X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "B" => Quotient (MulAction.orbitRel G X)
local notation "π" => Quotient.mk (MulAction.orbitRel G X)

/-- The genuine local section of the actual quotient projection,
using the identity slot of the chosen saturated product. -/
theorem exists_nativeOrbitQuotientSmoothSection
    (s : ∀ b : B, NativeOrbitChartData D G E X H b) (b : B) :
    letI := nativeOrbitQuotientChartedSpace s
    ∃ (U : Set B) (j : B → X), IsOpen U ∧ b ∈ U ∧
      ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ j U ∧
      (∀ y ∈ U, π (j y) = y) ∧
      (∀ y ∈ U, j y = (s b).product (1,(s b).chart y)) := by
  letI := nativeOrbitQuotientChartedSpace s
  letI := nativeOrbitQuotientIsManifold s
  let v := s b
  let r := recodeOrbitChart v.A v.chart
  have hs : r.source = v.chart.source := recodeOrbitChart_source v.A v.chart
  have hr : ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ r r.source := contMDiffOn_chart
  let t : B → G × v.K := fun y ↦ (1,v.A (r y))
  let j : B → X := v.product ∘ t
  have ht : ContMDiffOn 𝓘(ℝ,H) (𝓘(ℝ,D).prod 𝓘(ℝ,v.K)) ∞ t r.source :=
    contMDiffOn_const.prodMk (v.A.contDiff.contMDiff.comp_contMDiffOn hr)
  have hA (y : B) : v.A (r y) = v.chart y := by
    change v.A (v.A.symm (v.chart y)) = _
    exact v.A.apply_symm_apply _
  have hv : MapsTo t r.source v.product.source := by
    intro y hy
    rw [v.sourceProduct,hs] at *
    change (1,v.A (r y)) ∈ (univ : Set G) ×ˢ v.chart.target
    rw [hA]
    exact ⟨mem_univ _, v.chart.map_source hy⟩
  refine ⟨r.source,j,r.open_source, hs.symm ▸ v.center,
    v.smoothProduct.comp ht hv,?_,?_⟩
  · intro y hy
    have hy' : y ∈ v.chart.source := hs ▸ hy
    change π (v.product (1,v.A (r y))) = y
    rw [hA, ← v.write _ (v.chart.map_source hy'),v.chart.left_inv hy']
  · intro y _
    change v.product (1,v.A (r y)) = _
    rw [hA]

#print axioms exists_nativeOrbitQuotientSmoothSection
end Sections

section Pullback
variable {X A Y B Z C : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace A] [ChartedSpace X A]
  [TopologicalSpace B] [ChartedSpace Y B]
  [TopologicalSpace C] [ChartedSpace Z C]

private theorem form_pullback_comp_diff {k : ℕ} (f : A → B) (g : B → C)
    (hf : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ f) (hg : ContMDiff 𝓘(ℝ,Y) 𝓘(ℝ,Z) ∞ g)
    (β : Form Z C k) :
    Form.pullback (E := X) f (Form.pullback (E := Y) g β) = Form.pullback (E := X) (g ∘ f) β := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro u
  have h := mfderiv_comp p (hg.mdifferentiableAt (x := f p) (by simp))
    (hf.mdifferentiableAt (x := p) (by simp))
  change β (g (f p)) (fun j ↦ mfderiv 𝓘(ℝ,Y) 𝓘(ℝ,Z) g (f p)
    (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Y) f p (u j))) =
    β (g (f p)) (fun j ↦ mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Z) (g ∘ f) p (u j))
  congr 1
  funext j
  exact (congrArg (fun L : X →L[ℝ] Z ↦ L (u j)) h).symm

end Pullback

section Level
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
variable (μ : M → D →L[ℝ] ℝ)
local notation "Z" => {x : M // μ x = 0}
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ Q - Module.finrank ℝ D))

/-- The literal level pullback is invariant under the actual restricted
action, by functoriality and ambient symplectic invariance. -/
theorem regularZeroPullback_action_invariant (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hη : ψ.IsSymplectic η) (g : G) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    Form.pullback ((regularZeroSmoothAction ψ η μ h hr).action g)
      (zeroLevelPullback ψ η μ h hr) = zeroLevelPullback ψ η μ h hr := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  let a := regularZeroSmoothAction ψ η μ h hr
  let i : Z → M := Subtype.val
  have hi := regularFiberInclusion_contMDiff (E := E) μ 0 h.smooth hr
  have ha : ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,Q) ∞ (a.action g) :=
    a.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (ψ.action g) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hc : i ∘ a.action g = ψ.action g ∘ i := rfl
  change Form.pullback (a.action g) (Form.pullback i η.form) = Form.pullback i η.form
  rw [form_pullback_comp_diff _ _ ha hi, hc, ← form_pullback_comp_diff _ _ hi hg, hη g]

variable [CompactSpace G] [LieGroup 𝓘(ℝ,D) ∞ G] [T2Space M]

/-- The V178 descended tensor at a point of the level, for the actual
V188 quotient differential, not a freely supplied projection. -/
def regularZeroReducedTensorAt (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1)
    (p : Z) : H [⋀^Fin 2]→L[ℝ] ℝ := by
  letI : MulAction G Z := zeroLevelAction h
  letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
  exact reductionTargetAlternating ψ η μ h hr (Quotient.mk (MulAction.orbitRel G Z)) p
    (regularZeroNativeQuotientDifferential_surjective_ker ψ η μ h hr hf p).1

theorem regularZeroReducedTensorAt_pullback (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1)
    (p : Z) :
    letI : MulAction G Z := zeroLevelAction h
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
    (regularZeroReducedTensorAt ψ η μ h hr hf p).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,H) (Quotient.mk (MulAction.orbitRel G Z)) p) =
      zeroLevelPullback ψ η μ h hr p := by
  letI : MulAction G Z := zeroLevelAction h
  letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
  exact reductionTargetAlternating_pullback ψ η μ (F := H) h hr (Quotient.mk (MulAction.orbitRel G Z)) p
    (regularZeroNativeQuotientDifferential_surjective_ker ψ η μ h hr hf p).1
    (regularZeroNativeQuotientDifferential_surjective_ker ψ η μ h hr hf p).2

/-- Compatibility across all representatives is proved from ambient
symplectic invariance and the invariant actual quotient map. -/
theorem regularZeroReducedTensorAt_orbit_invariant (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1)
    (hη : ψ.IsSymplectic η) (p : Z) (g : G) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    regularZeroReducedTensorAt ψ η μ h hr hf ((regularZeroSmoothAction ψ η μ h hr).action g p) =
    regularZeroReducedTensorAt ψ η μ h hr hf p := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI : MulAction G Z := zeroLevelAction h
  letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
  let π := Quotient.mk (MulAction.orbitRel G Z)
  let a := (regularZeroSmoothAction ψ η μ h hr).action g
  let q := a p
  have hπ := regularZeroNativeQuotientProjection_contMDiff ψ η μ h hr hf
  have ha : ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,Q) ∞ a :=
    (regularZeroSmoothAction ψ η μ h hr).smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hEq : π ∘ a = π := by
    funext x
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g,rfl⟩)
  have hd := mfderiv_comp p (hπ.mdifferentiableAt (x := q) (by simp))
    (ha.mdifferentiableAt (x := p) (by simp))
  rw [hEq] at hd
  have hInv := congrFun (regularZeroPullback_action_invariant ψ η μ h hr hη g) p
  let A := mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,Q) a p
  let dπ (x : Z) : Q →L[ℝ] H := mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,H) π x
  let Bp := regularZeroReducedTensorAt ψ η μ h hr hf p
  let Bq := regularZeroReducedTensorAt ψ η μ h hr hf q
  change Bq = Bp
  have hi : (zeroLevelPullback ψ η μ h hr q).compContinuousLinearMap A =
      zeroLevelPullback ψ η μ h hr p := hInv
  have he : Bq.compContinuousLinearMap (dπ p) = zeroLevelPullback ψ η μ h hr p := by
    have hq : Bq.compContinuousLinearMap (dπ q) = zeroLevelPullback ψ η μ h hr q :=
      regularZeroReducedTensorAt_pullback ψ η μ h hr hf q
    change dπ p = (dπ q).comp A at hd
    rw [hd]
    exact (show Bq.compContinuousLinearMap ((dπ q).comp A) =
      (Bq.compContinuousLinearMap (dπ q)).compContinuousLinearMap A from rfl).trans
      ((congrArg (fun T : Q [⋀^Fin 2]→L[ℝ] ℝ ↦ T.compContinuousLinearMap A) hq).trans hi)
  exact reductionTargetAlternating_unique ψ η μ (F := H) h hr π p
    (regularZeroNativeQuotientDifferential_surjective_ker ψ η μ h hr hf p).1
    (regularZeroNativeQuotientDifferential_surjective_ker ψ η μ h hr hf p).2 Bq he

/-- The honest quotient form field, using quotient elimination with
the checked representative-invariance proof. -/
def regularZeroReducedForm (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1)
    (hη : ψ.IsSymplectic η) :
    letI : MulAction G Z := zeroLevelAction h
    letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
    Form H (Quotient (MulAction.orbitRel G Z)) 2 := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI : MulAction G Z := zeroLevelAction h
  letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
  refine Quotient.lift (regularZeroReducedTensorAt ψ η μ h hr hf) ?_
  intro p q hpq
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hpq)
  rw [← hg]
  exact regularZeroReducedTensorAt_orbit_invariant ψ η μ h hr hf hη q g

theorem regularZeroReducedForm_pullback (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1)
    (hη : ψ.IsSymplectic η) :
    letI : MulAction G Z := zeroLevelAction h
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
    Form.pullback (E := Q) (Quotient.mk (MulAction.orbitRel G Z))
      (regularZeroReducedForm ψ η μ h hr hf hη) = zeroLevelPullback ψ η μ h hr := by
  letI : MulAction G Z := zeroLevelAction h
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
  funext p
  exact regularZeroReducedTensorAt_pullback ψ η μ h hr hf p

theorem regularZeroReducedForm_nondegenerate (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1)
    (hη : ψ.IsSymplectic η) :
    letI : MulAction G Z := zeroLevelAction h
    letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
    (regularZeroReducedForm ψ η μ h hr hf hη).IsNondegenerate := by
  letI : MulAction G Z := zeroLevelAction h
  letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
  intro b
  refine Quotient.inductionOn b ?_
  intro p u hu
  exact reductionTargetAlternating_nondegenerate ψ η μ (F := H) h hr
    (Quotient.mk (MulAction.orbitRel G Z)) p
    (regularZeroNativeQuotientDifferential_surjective_ker ψ η μ h hr hf p).1
    (regularZeroNativeQuotientDifferential_surjective_ker ψ η μ h hr hf p).2 u hu

/-- On an actual open neighborhood of every quotient point the
descended tensor is the pullback by a genuinely smooth local section
composed with the ambient inclusion. -/
theorem regularZeroReducedForm_locally_ambientPullback (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1)
    (hη : ψ.IsSymplectic η) :
    letI : MulAction G Z := zeroLevelAction h
    let B := Quotient (MulAction.orbitRel G Z)
    letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
    ∀ b : B, ∃ (U : Set B) (j : B → M), IsOpen U ∧ b ∈ U ∧
      ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ j U ∧
      ∀ y ∈ U, regularZeroReducedForm ψ η μ h hr hf hη y =
        (Form.pullback (E := H) j η.form) y := by
  letI : MulAction G Z := zeroLevelAction h
  let B := Quotient (MulAction.orbitRel G Z)
  let π := Quotient.mk (MulAction.orbitRel G Z)
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
  let β := regularZeroReducedForm ψ η μ h hr hf hη
  let i : Z → M := Subtype.val
  have hi : ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,E) ∞ i := regularFiberInclusion_contMDiff (E := E) μ 0 h.smooth hr
  have hπ := regularZeroNativeQuotientProjection_contMDiff ψ η μ h hr hf
  intro _ b
  obtain ⟨U,s,hU,hb,hs,hπs,_⟩ :=
    exists_nativeOrbitQuotientSmoothSection (regularZeroNativeOrbitData ψ η μ h hr hf) b
  refine ⟨U,i ∘ s,hU,hb,hi.comp_contMDiffOn hs,?_⟩
  intro y hy
  have hs' := ((hs y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcomp : (π ∘ s) =ᶠ[𝓝 y] id :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hy) hπs
  let ds : H →L[ℝ] Q := mfderiv 𝓘(ℝ,H) 𝓘(ℝ,Q) s y
  let dπ : Q →L[ℝ] H := mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,H) π (s y)
  let di : Q →L[ℝ] E := mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,E) i (s y)
  have hr' : dπ.comp ds = ContinuousLinearMap.id ℝ H :=
    (mfderiv_comp y (hπ.mdifferentiableAt (x := s y) (by simp)) hs').symm.trans
      ((hcomp.mfderiv_eq (I := 𝓘(ℝ,H)) (I' := 𝓘(ℝ,H))).trans mfderiv_id)
  have hl : (show H →L[ℝ] E from mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) (i ∘ s) y) = di.comp ds :=
    mfderiv_comp y (hi.mdifferentiableAt (x := s y) (by simp)) hs'
  have hβ := congrFun (regularZeroReducedForm_pullback ψ η μ h hr hf hη) (s y)
  change (β (π (s y))).compContinuousLinearMap dπ = (η.form (i (s y))).compContinuousLinearMap di at hβ
  have hqp : π (s y) = y := hπs y hy
  rw [hqp] at hβ
  change β y = (η.form (i (s y))).compContinuousLinearMap
    (show H →L[ℝ] E from mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) (i ∘ s) y)
  rw [hl]
  calc
    β y = ((β y).compContinuousLinearMap dπ).compContinuousLinearMap ds := by
      change β y = (β y).compContinuousLinearMap (dπ.comp ds)
      rw [hr']
      rfl
    _ = ((η.form (i (s y))).compContinuousLinearMap di).compContinuousLinearMap ds := by
      rw [hβ]
    _ = _ := rfl

#print axioms regularZeroReducedForm
#print axioms regularZeroReducedForm_pullback
#print axioms regularZeroReducedForm_nondegenerate
#print axioms regularZeroReducedForm_locally_ambientPullback
#print axioms regularZeroPullback_action_invariant
#print axioms regularZeroReducedTensorAt_pullback
#print axioms regularZeroReducedTensorAt_orbit_invariant
end Level

end CannasHarness.Smooth.Ch23ProperSlice
