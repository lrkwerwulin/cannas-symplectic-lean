import CannasHarness.CodexAIGCChapter24NativeRegularSliceChart

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Topology
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "Iₑ" => 𝓘(ℝ,E)
local notation "F" => (D →L[ℝ] ℝ)

/-- The local slice is an actual open-coordinate face in an ambient
manifold chart. Its point set really lies in the moment fiber, is
invariant under the true stabilizer, and is parametrized smoothly and
bijectively by an open neighborhood of the joint kernel. -/
structure NativeInvariantLocalSlice
    (ψ : SmoothAction D G E M) (μ : M → F) (p : M)
    {O : Submodule ℝ E} (P : E →L[ℝ] O) where
  points : Set M
  modelOpen : Set (momentCutKernel μ p P)
  at_base : p ∈ points
  level : ∀ x ∈ points, μ x = μ p
  invariant : ∀ g : ψ.stabilizer p, Set.MapsTo (ψ.action g.val) points points
  open_model : IsOpen modelOpen
  zero_mem : 0 ∈ modelOpen
  param : momentCutKernel μ p P → M
  param_zero : param 0 = p
  param_smooth : ContMDiffOn 𝓘(ℝ,momentCutKernel μ p P) Iₑ ∞ param modelOpen
  param_injective : Set.InjOn param modelOpen
  param_image : param '' modelOpen = points
  chart : OpenPartialHomeomorph M ((F × O) × momentCutKernel μ p P)
  chart_smooth : ContMDiffOn Iₑ 𝓘(ℝ,(F × O) × momentCutKernel μ p P) ∞ chart chart.source
  chart_inv_smooth : ContMDiffOn 𝓘(ℝ,(F × O) × momentCutKernel μ p P) Iₑ ∞ chart.symm chart.target
  chart_face : points = {x ∈ chart.source | (chart x).1 = (μ p,0)}
  from_coordinates : ∀ v ∈ modelOpen, param v = chart.symm ((μ p,0),v)

omit [FiniteDimensional ℝ D] in
theorem exists_nativeInvariantLocalSlice_of_projection
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → F)
    (hμ : IsMomentMap ψ η μ) (p : M) (hreg : Function.Surjective (momentLinear (E := E) μ p))
    [Fintype ↥(ψ.stabilizer p)]
    (C : NativeFiniteEquivariantChart ψ p) (P : E →L[ℝ] (orbitLinear ψ p).range)
    (hP : ∀ o : (orbitLinear ψ p).range, P o.val = o)
    (hPA : ∀ (g : ψ.stabilizer p) v, P (stabilizerTangent ψ p g v) = P v) :
    Nonempty (NativeInvariantLocalSlice ψ μ p P) := by
  let K := momentCutKernel μ p P
  obtain ⟨c,hp,hsub,hc0,hc,hSm,hInv⟩ := exists_nativeMomentCutChart ψ η μ hμ p hreg C P hP
  let U : Set M := {x | ∀ g : ψ.stabilizer p, ψ.action g.val x ∈ c.source}
  have hU : IsOpen U := by
    have he : U = ⋂ g : ψ.stabilizer p, (ψ.action g.val) ⁻¹' c.source := by ext x; simp [U]
    rw [he]
    exact isOpen_iInter_of_finite fun g ↦ c.open_source.preimage
      (fixedElement_contMDiff ψ g.val).continuous
  have hpU : p ∈ U := by
    intro g
    rw [show ψ.action g.val p = p from g.property]
    exact hp
  let e := c.restrOpen U hU
  have hpE : p ∈ e.source := ⟨hp,hpU⟩
  have hE : e p = ((μ p,0),0) := hc0
  have hS (g : ψ.stabilizer p) : MapsTo (ψ.action g.val) e.source e.source := by
    intro x hx
    have hU' : ψ.action g.val x ∈ U := by
      intro h
      rw [← ψ.mul]
      exact hx.2 (h*g)
    exact ⟨hx.2 g,hU'⟩
  let S := {x ∈ e.source | (e x).1 = (μ p,0)}
  have hpS : p ∈ S := ⟨hpE,congrArg Prod.fst hE⟩
  have hEq : ∀ x ∈ e.source, (e x).1 = (μ x,P (C.map x)) := fun x hx ↦ hc x hx.1
  have hLevel : ∀ x ∈ S, μ x = μ p := fun x hx ↦
    congrArg Prod.fst ((hEq x hx.1).symm.trans hx.2)
  have hAct (g : ψ.stabilizer p) : MapsTo (ψ.action g.val) S S := by
    intro x hx
    refine ⟨hS g hx.1,?_⟩
    rw [hEq _ (hS g hx.1),momentValue_preserved_comm ψ η μ hμ g.val x,
      C.equivariant g x (hsub hx.1.1),hPA]
    exact (hEq x hx.1).symm.trans hx.2
  let a := fun v : K ↦ ((μ p,(0 : (orbitLinear ψ p).range)),v)
  let V := a ⁻¹' e.target
  let j := e.symm ∘ a
  have hV : IsOpen V := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have h0 : (0 : K) ∈ V := by
    change ((μ p,0),(0 : K)) ∈ e.target
    exact hE ▸ e.map_source hpE
  have hj0 : j 0 = p := by
    change e.symm ((μ p,0),(0 : K)) = p
    rw [← hE,e.left_inv hpE]
  have hCinv : ContMDiffOn 𝓘(ℝ,(F × (orbitLinear ψ p).range) × K) Iₑ ∞ e.symm e.target :=
    hInv.mono inter_subset_left
  have ha : ContDiff ℝ ∞ a := contDiff_const.prodMk contDiff_id
  have hj : ContMDiffOn 𝓘(ℝ,K) Iₑ ∞ j V :=
    hCinv.comp ha.contMDiff.contMDiffOn (fun _ hv ↦ hv)
  have hinj : InjOn j V := by
    intro v hv w hw he
    have h := e.symm.injOn hv hw he
    exact congrArg Prod.snd h
  have himg : j '' V = S := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      refine ⟨e.map_target hv,?_⟩
      change (e (e.symm (a v))).1 = _
      rw [e.right_inv hv]
    · intro hx
      let v := (e x).2
      have he : a v = e x := Prod.ext hx.2.symm rfl
      refine ⟨v,?_,?_⟩
      · change a v ∈ e.target
        rw [he]
        exact e.map_source hx.1
      · change e.symm (a v) = x
        rw [he,e.left_inv hx.1]
  exact ⟨⟨S,V,hpS,hLevel,hAct,hV,h0,j,hj0,hj,hinj,himg,e,
    hSm.mono inter_subset_left,hCinv,rfl,fun _ _ ↦ rfl⟩⟩

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The coordinate face has the prescribed pointwise transverse tangent
kernel, as an actual ambient submodule and not merely up to dimension. -/
theorem momentCutKernel_eq_image_of_transverse
    (μ : M → F) (p : M) {O : Submodule ℝ E} (P : E →L[ℝ] O)
    (N : Submodule ℝ (momentKernel (E := E) μ p))
    (hN : ∀ v : momentKernel (E := E) μ p, P v.val = 0 ↔ v ∈ N) :
    momentCutKernel μ p P = N.map (momentKernel (E := E) μ p).subtype := by
  ext v
  constructor
  · intro hv
    have h : (momentLinear (E := E) μ p v, P v) = (0,0) := hv
    let w : momentKernel (E := E) μ p := ⟨v,congrArg Prod.fst h⟩
    exact ⟨w,(hN w).mp (congrArg Prod.snd h),rfl⟩
  · rintro ⟨w,hw,rfl⟩
    change (momentLinear (E := E) μ p w.val, P w.val) = (0,0)
    exact Prod.ext w.property ((hN w).mpr hw)

variable [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G] [T1Space M]

/-- The already verified invariant tangent complement of a genuine
regular moment point is installed as an actual nonlinear local
stabilizer-invariant coordinate slice. No quotient atlas is asserted. -/
theorem momentRegular_exists_nonlinearInvariantSlice
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → F)
    (hμ : IsMomentMap ψ η μ) (p : M) (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    ∃ (N : Submodule ℝ (momentKernel (E := E) μ p))
      (P : E →L[ℝ] (orbitLinear ψ p).range),
      IsCompl (orbitInMomentKernel ψ μ p) N ∧
        momentCutKernel μ p P = N.map (momentKernel (E := E) μ p).subtype ∧
        Nonempty (NativeInvariantLocalSlice ψ μ p P) := by
  letI : Finite ↥(ψ.stabilizer p) := stabilizer_finite_of_moment_regular ψ η μ hμ p hreg
  letI : Fintype ↥(ψ.stabilizer p) := Fintype.ofFinite _
  obtain ⟨N,_,hC,hN,_⟩ := momentRegular_exists_stabilizerInvariant_tangentSlice ψ η μ hμ p hreg
  obtain ⟨P,hP,hPA,hKer⟩ := exists_nativeAmbientSliceProjection ψ η μ hμ p N hC hN
  obtain ⟨C,_⟩ := exists_nativeFiniteEquivariantChart ψ p
  exact ⟨N,P,hC,momentCutKernel_eq_image_of_transverse μ p P N hKer,
    exists_nativeInvariantLocalSlice_of_projection ψ η μ hμ p hreg C P hP hPA⟩

end CannasHarness.Smooth.Ch24FiniteSlice
