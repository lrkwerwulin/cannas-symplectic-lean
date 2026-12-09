import CannasHarness.CodexAIGCChapter24NativeEquivariantRetraction
import CannasHarness.CodexAIGCChapter24NativeTransporter

/-! The actual moment/gauge equations and the equivariant transverse
coordinate are used in the same IFT, not separately linearized. -/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

section Split

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem bijective_prod_of_surjective_retraction
    (L : E →L[ℝ] F) (hL : Function.Surjective L)
    (R : E →L[ℝ] L.ker) (hR : ∀ v : L.ker, R v.val = v) :
    Function.Bijective (L.prod R) := by
  constructor
  · intro x y h
    have h₁ : L x = L y := congrArg Prod.fst h
    have h₂ : R x = R y := congrArg Prod.snd h
    let v : L.ker := ⟨x-y,by change L (x-y) = 0; rw [map_sub,h₁,sub_self]⟩
    have hv : R v.val = 0 := by
      change R (x-y) = 0
      rw [map_sub,h₂,sub_self]
    have hEq : v = 0 := (hR v).symm.trans hv
    exact sub_eq_zero.mp (congrArg Subtype.val hEq)
  · intro z
    obtain ⟨x,hx⟩ := hL z.1
    let v := z.2 - R x
    refine ⟨x+v.val,Prod.ext ?_ ?_⟩
    · change L (x+v.val) = z.1
      rw [map_add,show L v.val = 0 from v.property,add_zero,hx]
    · change R (x+v.val) = z.2
      rw [map_add,hR]
      exact add_sub_cancel _ _

end Split

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "Iₑ" => 𝓘(ℝ,E)
local notation "F" => (D →L[ℝ] ℝ)

/-- The joint nonlinear cut has exact equivariant transverse
coordinates, on an invariant open source and on an invariant open
target. The first block is the literal moment level and orbit gauge. -/
theorem exists_nativeEquivariantMomentCutChart
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → F)
    (hμ : IsMomentMap ψ η μ) (p : M) (hreg : Function.Surjective (momentLinear (E := E) μ p))
    [Fintype ↥(ψ.stabilizer p)] (C : NativeFiniteEquivariantChart ψ p)
    (P : E →L[ℝ] (orbitLinear ψ p).range)
    (hP : ∀ o : (orbitLinear ψ p).range, P o.val = o)
    (hPA : ∀ (g : ψ.stabilizer p) v, P (stabilizerTangent ψ p g v) = P v) :
    let K := momentCutKernel μ p P
    let Z := (F × (orbitLinear ψ p).range) × K
    let B := momentCutTangent ψ η μ hμ p P hPA
    ∃ (R : E →L[ℝ] K) (e : OpenPartialHomeomorph M Z),
      (∀ v : K, R v.val = v) ∧ p ∈ e.source ∧ e p = ((μ p,0),0) ∧
      e.source ⊆ C.map.source ∧
      (∀ x ∈ e.source, e x = ((μ x,P (C.map x)),R (C.map x))) ∧
      ContMDiffOn Iₑ 𝓘(ℝ,Z) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,Z) Iₑ ∞ e.symm e.target ∧
      (∀ h : ψ.stabilizer p, MapsTo (ψ.action h.val) e.source e.source) ∧
      (∀ h : ψ.stabilizer p, ∀ x ∈ e.source,
        e (ψ.action h.val x) = ((e x).1,B h (e x).2)) ∧
      (∀ h : ψ.stabilizer p, MapsTo (fun z : Z ↦ (z.1,B h z.2)) e.target e.target) ∧
      ∀ h : ψ.stabilizer p, ∀ z ∈ e.target, e.symm (z.1,B h z.2) = ψ.action h.val (e.symm z) := by
  dsimp only
  let O := (orbitLinear ψ p).range
  let V := F × O
  let K := momentCutKernel μ p P
  let Z := V × K
  let B := momentCutTangent ψ η μ hμ p P hPA
  let T := momentLinear (E := E) μ p
  let L : E →L[ℝ] V := T.prod P
  obtain ⟨R,hR,hRA⟩ := exists_nativeEquivariantCutRetraction ψ η μ hμ p P hPA
  have hO := orbitRange_le_momentKernel ψ η μ hμ p
  have hL : Function.Surjective L := by
    intro y
    obtain ⟨x,hx⟩ := hreg y.1
    let z : O := y.2 - P x
    refine ⟨x+z.val,Prod.ext ?_ ?_⟩
    · change T (x+z.val) = y.1
      rw [map_add,show T z.val = 0 from hO z.property,add_zero,hx]
    · change P (x+z.val) = y.2
      rw [map_add,hP]
      exact add_sub_cancel _ _
  let Q : E ≃L[ℝ] Z :=
    (LinearEquiv.ofBijective (L.prod R).toLinearMap
      (bijective_prod_of_surjective_retraction L hL R hR)).toContinuousLinearEquiv
  let c := C.map
  let m := μ ∘ c.symm
  let k : E → Z := fun y ↦ ((m y,P y),R y)
  have hT : (0 : E) ∈ c.target := C.at_center ▸ c.map_source C.mem_source
  have hc0 : c.symm (0 : E) = p := C.at_center ▸ c.left_inv C.mem_source
  have hm : ContDiffOn ℝ ∞ m c.target :=
    (hμ.smooth.comp_contMDiffOn C.smooth_inv).contDiffOn
  have hk : ContDiffOn ℝ ∞ k c.target :=
    (hm.prodMk P.contDiff.contDiffOn).prodMk R.contDiff.contDiffOn
  have hkD : HasFDerivAt k (Q : E →L[ℝ] Z) (0 : E) :=
    (nativeMomentCut_inChart_derivative ψ η μ hμ p C P).prodMk R.hasFDerivAt
  obtain ⟨d,hd,_,he,hds,hdi⟩ := squareSmoothPatch_of_equiv_derivative k Q 0
    c.target c.open_target hT hk hkD
  let e := c.trans d
  have hp : p ∈ e.source := by
    refine ⟨C.mem_source,?_⟩
    change C.map p ∈ d.source
    rw [C.at_center]
    exact hd
  have eP : e p = ((μ p,0),0) := by
    change d (c p) = _
    rw [C.at_center,he]
    change ((μ (c.symm 0),P 0),R 0) = _
    rw [hc0,map_zero,map_zero]
  have eEq (x : M) (hx : x ∈ e.source) : e x = ((μ x,P (c x)),R (c x)) := by
    change d (c x) = _
    rw [he]
    change ((μ (c.symm (c x)),P (c x)),R (c x)) = _
    rw [c.left_inv hx.1]
  have hSm : ContMDiffOn Iₑ 𝓘(ℝ,Z) ∞ e e.source :=
    hds.contMDiffOn.comp (C.smooth.mono inter_subset_left) inter_subset_right
  have hInv : ContMDiffOn 𝓘(ℝ,Z) Iₑ ∞ e.symm e.target :=
    C.smooth_inv.comp (hdi.contMDiffOn.mono inter_subset_left) inter_subset_right
  let U : Set M := ⋂ h : ψ.stabilizer p, (ψ.action h.val) ⁻¹' e.source
  have hU : IsOpen U := isOpen_iInter_of_finite fun h : ψ.stabilizer p ↦
    e.open_source.preimage (fixedElement_contMDiff ψ h.val).continuous
  have hpU : p ∈ U := by
    apply mem_iInter.mpr
    intro h
    change ψ.action h.val p ∈ e.source
    rwa [show ψ.action h.val p = p from h.property]
  let f := e.restrOpen U hU
  have hSrc (h : ψ.stabilizer p) : MapsTo (ψ.action h.val) f.source f.source := by
    intro x hx
    refine ⟨mem_iInter.mp hx.2 h,?_⟩
    apply mem_iInter.mpr
    intro g
    have hg := mem_iInter.mp hx.2 (g*h)
    change ψ.action g.val (ψ.action h.val x) ∈ e.source
    rw [← ψ.mul]
    exact hg
  have hFor (h : ψ.stabilizer p) (x : M) (hx : x ∈ f.source) :
      f (ψ.action h.val x) = ((f x).1,B h (f x).2) := by
    change e (ψ.action h.val x) = ((e x).1,B h (e x).2)
    rw [eEq _ (hSrc h hx).1,eEq _ hx.1,momentValue_preserved_comm ψ η μ hμ,
      C.equivariant h x hx.1.1,hPA,hRA]
  have hTgt (h : ψ.stabilizer p) : MapsTo (fun z : Z ↦ (z.1,B h z.2)) f.target f.target := by
    intro z hz
    have h := f.map_source (hSrc h (f.map_target hz))
    rwa [hFor _ _ (f.map_target hz),f.right_inv hz] at h
  refine ⟨R,f,hR,⟨hp,hpU⟩,eP,fun _ hx ↦ hx.1.1,
    fun x hx ↦ eEq x hx.1,hSm.mono inter_subset_left,hInv.mono inter_subset_left,hSrc,hFor,hTgt,?_⟩
  intro h z hz
  have hx := f.map_target hz
  have heq := hFor h (f.symm z) hx
  rw [f.right_inv hz] at heq
  rw [← heq,f.left_inv (hSrc h hx)]

end CannasHarness.Smooth.Ch24FiniteSlice
