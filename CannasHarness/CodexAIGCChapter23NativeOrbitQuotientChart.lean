import CannasHarness.CodexAIGCChapter23SaturatedSmoothSlice

/-! Cannas da Silva §23.2 PDF152:b005–006: the native orbit quotient of a
saturated slice product has the parameter neighborhood as an actual open
chart; the quotient map is second projection in that chart. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch23ProperSlice
open Ch23MomentImage

section Topology
variable {G X Y : Type*} [Group G] [MulAction G X]
  [TopologicalSpace X] [TopologicalSpace Y] [ContinuousConstSMul G X]
  [TopologicalSpace G]
local notation "B" => Quotient (MulAction.orbitRel G X)
local notation "π" => Quotient.mk (MulAction.orbitRel G X)

/-- On the real orbit quotient and its quotient topology, the second
coordinate of a saturated product defines an open partial homeomorphism. -/
theorem exists_nativeOrbitQuotientChart (s : Y → X) (W : Set Y)
    (d : OpenPartialHomeomorph (G × Y) X)
    (hsrc : d.source = univ ×ˢ W) (hW : IsOpen W)
    (hact : EqOn d (fun gs : G × Y ↦ gs.1 • s gs.2) d.source) :
    ∃ c : OpenPartialHomeomorph B Y,
      c.source = π '' d.target ∧ c.target = W ∧ π ⁻¹' c.source = d.target ∧
      (∀ x ∈ d.target, c (π x) = (d.symm x).2) ∧
      (∀ w ∈ W, c.symm w = π (s w)) := by
  have hproj (g : G) (x : X) (hx : x ∈ d.target) :
      g • x ∈ d.target ∧ (d.symm (g • x)).2 = (d.symm x).2 := by
    let a := d.symm x
    have ha : a ∈ d.source := d.map_target hx
    have ha' : (g * a.1,a.2) ∈ d.source := by
      rw [hsrc] at ha ⊢
      exact ⟨mem_univ _,ha.2⟩
    have hval : d (g * a.1,a.2) = g • x := by
      rw [hact ha']
      change (g * a.1) • s a.2 = g • x
      rw [mul_smul]
      exact congrArg (g • ·) ((hact ha).symm.trans (d.right_inv hx))
    have hi : (d.symm (d (g * a.1,a.2))).2 = a.2 := by
      have h := congrArg Prod.snd (d.left_inv ha')
      exact h
    exact ⟨hval ▸ d.map_source ha',
      (congrArg (fun y : X ↦ (d.symm y).2) hval).symm.trans
        hi⟩
  let V := π '' d.target
  have hπ : IsOpenQuotientMap (π : X → B) := MulAction.isOpenQuotientMap_quotientMk
  have hV : IsOpen V := hπ.isOpenMap _ d.open_target
  have hpre : π ⁻¹' V = d.target := by
    ext x
    constructor
    · rintro ⟨y,hy,hyx⟩
      have hr := Quotient.exact hyx.symm
      obtain ⟨g,hg⟩ := (MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hr))
      exact hg ▸ (hproj g y hy).1
    · intro hx
      exact ⟨x,hx,rfl⟩
  let f : B → Y := fun q ↦ (d.symm q.out).2
  let r : Y → B := fun w ↦ π (d (1,w))
  have hcoord (x : X) (hx : x ∈ d.target) : f (π x) = (d.symm x).2 := by
    have hr := Quotient.exact (Quotient.out_eq (π x))
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hr)
    change (d.symm (π x).out).2 = (d.symm x).2
    rw [← hg]
    exact (hproj g x hx).2
  have hrmap (w : Y) (hw : w ∈ W) : (1,w) ∈ d.source := by
    rw [hsrc]
    exact ⟨mem_univ _,hw⟩
  have hrEq (w : Y) (hw : w ∈ W) : r w = π (s w) := by
    change π (d (1,w)) = π (s w)
    rw [hact (hrmap w hw)]
    exact congrArg π (one_smul G (s w))
  let c : OpenPartialHomeomorph B Y :=
    { toFun := f
      invFun := r
      source := V
      target := W
      map_source' := by
        rintro _ ⟨x,hx,rfl⟩
        rw [hcoord x hx]
        have hs := d.map_target hx
        rw [hsrc] at hs
        exact hs.2
      map_target' := fun w hw ↦ ⟨d (1,w),d.map_source (hrmap w hw),rfl⟩
      left_inv' := by
        rintro _ ⟨x,hx,rfl⟩
        let w := (d.symm x).2
        have hw : w ∈ W := (hsrc ▸ d.map_target hx).2
        rw [hcoord x hx,hrEq w hw]
        apply Quotient.sound
        apply MulAction.orbitRel_apply.mpr
        apply MulAction.mem_orbit_iff.mpr
        refine ⟨(d.symm x).1⁻¹,?_⟩
        have heq : (d.symm x).1 • s w = x :=
          (hact (d.map_target hx)).symm.trans (d.right_inv hx)
        exact (congrArg ((d.symm x).1⁻¹ • ·) heq).symm.trans (inv_smul_smul _ _)
      right_inv' := by
        intro w hw
        change f (π (d (1,w))) = w
        rw [hcoord _ (d.map_source (hrmap w hw)),d.left_inv (hrmap w hw)]
      open_source := hV
      open_target := hW
      continuousOn_toFun := by
        apply (hπ.isQuotientMap.continuousOn_isOpen_iff hV).mpr
        rw [hpre]
        exact d.continuousOn_symm.snd.congr (fun x hx ↦ hcoord x hx)
      continuousOn_invFun := by
        have hi : Continuous (fun w : Y ↦ ((1 : G),w)) := continuous_const.prodMk continuous_id
        exact hπ.continuous.comp_continuousOn
          (d.continuousOn.comp hi.continuousOn hrmap) }
  exact ⟨c,rfl,rfl,hpre,hcoord,hrEq⟩

#print axioms exists_nativeOrbitQuotientChart
end Topology

section Level

open Ch23MomentImage
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
variable (μ : M → D →L[ℝ] ℝ)
local notation "Z" => {x : M // μ x = 0}
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))

/-- An actual open chart near the orbit of a free point on the literal
regular zero level. The quotient is Hausdorff with its original topology;
the chart and slice product commute literally with the native projection. -/
theorem exists_regularZeroOrbitQuotientChart (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) (hfree : ∀ g : G, ψ.action g p.val = p.val → g = 1) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI : MulAction G Z := zeroLevelAction h
    let B := Quotient (MulAction.orbitRel G Z)
    let π := Quotient.mk (MulAction.orbitRel G Z)
    let a := regularZeroSmoothAction ψ η μ h hr
    T2Space B ∧ IsOpenQuotientMap π ∧
    ∃ (K : Submodule ℝ Q) (W : Set K) (d : OpenPartialHomeomorph (G × K) Z)
      (c : OpenPartialHomeomorph B K),
      IsCompl (orbitLinear a p).range K ∧ IsOpen W ∧ 0 ∈ W ∧
      d.source = univ ×ˢ W ∧ p ∈ d.target ∧
      EqOn d (chartSliceProduct a p K) d.source ∧
      ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,Q) ∞ d d.source ∧
      ContMDiffOn 𝓘(ℝ,Q) (𝓘(ℝ,D).prod 𝓘(ℝ,K)) ∞ d.symm d.target ∧
      c.source = π '' d.target ∧ π p ∈ c.source ∧ c.target = W ∧
      π ⁻¹' c.source = d.target ∧
      (∀ x ∈ d.target, c (π x) = (d.symm x).2) ∧
      (∀ w ∈ W, c.symm w = π (chartSlice p K w)) := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
  letI : MulAction G Z := zeroLevelAction h
  let a := regularZeroSmoothAction ψ η μ h hr
  haveI : ContinuousSMul G Z := ⟨a.smooth.continuous⟩
  haveI : ProperSMul G Z := compactAction_proper
  obtain ⟨K,W,d,hK,hW,h0,hd,hp,_,he,hF,hI⟩ :=
    exists_regularZeroSaturatedSmoothSlice ψ η μ h hr p hfree
  obtain ⟨c,hc,hT,hpre,hco,hci⟩ :=
    exists_nativeOrbitQuotientChart (chartSlice p K) W d hd hW he
  have hcp : Quotient.mk (MulAction.orbitRel G Z) p ∈ c.source := by
    rw [hc]
    exact mem_image_of_mem _ hp
  exact ⟨inferInstance,MulAction.isOpenQuotientMap_quotientMk,
    K,W,d,c,hK,hW,h0,hd,hp,he,hF,hI,hc,hcp,hT,hpre,hco,hci⟩

#print axioms exists_regularZeroOrbitQuotientChart
end Level

end CannasHarness.Smooth.Ch23ProperSlice
