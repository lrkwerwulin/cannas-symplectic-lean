import CannasHarness.CodexAIGCChapter24NativeManifoldSmoothInverse
import CannasHarness.CodexAIGCChapter24NativeGauge

/-! The actual local orbit correction is smooth on a common open
domain, uniquely normalized near the identity, and compatible with the
true stabilizer where both points are in the domain. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "Iᴅ" => 𝓘(ℝ,D)
local notation "Iₑ" => 𝓘(ℝ,E)

/-- A genuinely smooth normalized solution to the exact gauge equation,
with uniform uniqueness for all nearby starting points. -/
structure NativeSmoothGaugeCorrection (ψ : SmoothAction D G E M) (p : M)
    (C : NativeFiniteEquivariantChart ψ p) {O : Submodule ℝ E} (P : E →L[ℝ] O) where
  domain : Set M
  open_domain : IsOpen domain
  mem_domain : p ∈ domain
  in_chart : domain ⊆ C.map.source
  unitPatch : Set G
  open_unitPatch : IsOpen unitPatch
  mem_unitPatch : (1 : G) ∈ unitPatch
  move : M → G
  smooth_move : ContMDiffOn Iₑ Iᴅ ∞ move domain
  moves_near : MapsTo move domain unitPatch
  mapped_in_chart : ∀ x ∈ domain, ψ.action (move x) x ∈ C.map.source
  solves : ∀ x ∈ domain, P (C.map (ψ.action (move x) x)) = 0
  unique : ∀ x ∈ domain, ∀ g ∈ unitPatch, P (C.map (ψ.action g x)) = 0 → g = move x

variable {ψ : SmoothAction D G E M} {p : M}
  {C : NativeFiniteEquivariantChart ψ p} {O : Submodule ℝ E} {P : E →L[ℝ] O}

theorem NativeSmoothGaugeCorrection.identity_on_zero (Q : NativeSmoothGaugeCorrection ψ p C P)
    (x : M) (hx : x ∈ Q.domain) (hx0 : P (C.map x) = 0) : Q.move x = 1 := by
  symm
  exact Q.unique x hx 1 Q.mem_unitPatch (by rw [ψ.one,hx0])

theorem NativeSmoothGaugeCorrection.smooth_corrected (Q : NativeSmoothGaugeCorrection ψ p C P) :
    ContMDiffOn Iₑ Iₑ ∞ (fun x : M ↦ ψ.action (Q.move x) x) Q.domain :=
  ψ.smooth.comp_contMDiffOn (Q.smooth_move.prodMk contMDiff_id.contMDiffOn)

/-- On the common correction domain the selected element is invariant
under a stabilizer element commuting with all group elements. This is
a consequence of exact normalization and actual uniqueness. -/
theorem NativeSmoothGaugeCorrection.move_invariant
    (Q : NativeSmoothGaugeCorrection ψ p C P)
    (hPA : ∀ (h : ψ.stabilizer p) v, P (stabilizerTangent ψ p h v) = P v)
    (h : ψ.stabilizer p) (hc : ∀ g : G, g * h.val = h.val * g)
    (x : M) (hx : x ∈ Q.domain) (hhx : ψ.action h.val x ∈ Q.domain) :
    Q.move (ψ.action h.val x) = Q.move x := by
  symm
  apply Q.unique _ hhx _ (Q.moves_near hx)
  rw [← ψ.mul,hc,ψ.mul,C.equivariant h _ (Q.mapped_in_chart x hx),hPA]
  exact Q.solves x hx

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Construct the smooth gauge correction by the actual inverse
function theorem in the paired orbit/point variables. The derivative
is the already established actual block triangular isomorphism. -/
theorem exists_nativeSmoothGaugeCorrection
    (ψ : SmoothAction D G E M) (p : M)
    (C : NativeFiniteEquivariantChart ψ p) (P : E →L[ℝ] (orbitLinear ψ p).range)
    (hP : ∀ o : (orbitLinear ψ p).range, P o.val = o)
    (hO : Function.Injective (orbitLinear ψ p)) :
    Nonempty (NativeSmoothGaugeCorrection ψ p C P) := by
  let O := (orbitLinear ψ p).range
  let a : G × M → M := fun q ↦ ψ.action q.1 q.2
  let Ω := a ⁻¹' C.map.source
  have hΩ : IsOpen Ω := C.map.open_source.preimage ψ.smooth.continuous
  have hpΩ : ((1 : G),p) ∈ Ω := by
    change ψ.action 1 p ∈ C.map.source
    rw [ψ.one]
    exact C.mem_source
  have hGauge : ContMDiffOn (Iᴅ.prod Iₑ) (𝓘(ℝ,O).prod Iₑ) ∞ (nativeGauge ψ p C P) Ω :=
    (P.contDiff.contMDiff.comp_contMDiffOn
      (C.smooth.comp ψ.smooth.contMDiffOn (fun _ h ↦ h))).prodMk contMDiffOn_snd
  have hB := nativeGauge_mfderiv_bijective ψ p C P hP hO
  letI : ChartedSpace (D × E) (G × M) :=
    (inferInstance : ChartedSpace (ModelProd D E) (G × M))
  letI : ChartedSpace (O × E) (O × M) :=
    (inferInstance : ChartedSpace (ModelProd O E) (O × M))
  have eD : 𝓘(ℝ,D × E) = Iᴅ.prod Iₑ := modelWithCornersSelf_prod
  have eO : 𝓘(ℝ,O × E) = 𝓘(ℝ,O).prod Iₑ := modelWithCornersSelf_prod
  letI : IsManifold 𝓘(ℝ,D × E) ∞ (G × M) := eD.symm ▸
    (inferInstance : IsManifold (Iᴅ.prod Iₑ) ∞ (G × M))
  letI : IsManifold 𝓘(ℝ,O × E) ∞ (O × M) := eO.symm ▸
    (inferInstance : IsManifold (𝓘(ℝ,O).prod Iₑ) ∞ (O × M))
  rw [← modelWithCornersSelf_prod,← modelWithCornersSelf_prod] at hGauge hB
  obtain ⟨d,hd,hdΩ,hdEq,_,hdInv⟩ :=
    exists_nativeSmoothInverse_of_bijective_mfderiv Ω hΩ hpΩ hGauge hB
  rw [modelWithCornersSelf_prod,modelWithCornersSelf_prod] at hdInv
  have hpD : d (1,p) = ((0 : O),p) := (hdEq hd).trans (nativeGauge_at_center ψ p C P)
  have hNd := d.open_source.mem_nhds hd
  rw [nhds_prod_eq] at hNd
  obtain ⟨N',hN',W',hW',hNW'⟩ := mem_prod_iff.mp hNd
  obtain ⟨N,hNN',hNo,hN1⟩ := mem_nhds_iff.mp hN'
  obtain ⟨W,hWW',hWo,hWp⟩ := mem_nhds_iff.mp hW'
  have hRect : N ×ˢ W ⊆ d.source := fun _ h ↦ hNW' ⟨hNN' h.1,hWW' h.2⟩
  let t : M → O × M := fun x ↦ (0,x)
  let V := t ⁻¹' d.target ∩ (W ∩ C.map.source)
  have hT : ContMDiff Iₑ (𝓘(ℝ,O).prod Iₑ) ∞ t := contMDiff_const.prodMk contMDiff_id
  have hV : IsOpen V := (d.open_target.preimage hT.continuous).inter
    (hWo.inter C.map.open_source)
  have hpV : p ∈ V := by
    refine ⟨?_,hWp,C.mem_source⟩
    change ((0 : O),p) ∈ d.target
    rw [← hpD]
    exact d.map_source hd
  let γ := fun x : M ↦ (d.symm (t x)).1
  have hInvOn : ContMDiffOn Iₑ (Iᴅ.prod Iₑ) ∞ (d.symm ∘ t) V :=
    hdInv.comp hT.contMDiffOn (fun _ h ↦ h.1)
  have hγ : ContMDiffOn Iₑ Iᴅ ∞ γ V := contMDiff_fst.comp_contMDiffOn hInvOn
  have hpγ : γ p = 1 := by
    change (d.symm ((0 : O),p)).1 = 1
    rw [← hpD,d.left_inv hd]
  let U := V ∩ γ ⁻¹' N
  have hU : IsOpen U := hγ.continuousOn.isOpen_inter_preimage hV hNo
  have hpU : p ∈ U := ⟨hpV,by change γ p ∈ N; rwa [hpγ]⟩
  have hCycle (x : M) (hx : x ∈ U) :
      d.symm (t x) = (γ x,x) ∧ nativeGauge ψ p C P (γ x,x) = (0,x) := by
    let v := d.symm (t x)
    have hv : v ∈ d.source := d.map_target hx.1.1
    have he : nativeGauge ψ p C P v = t x :=
      (hdEq hv).symm.trans (d.right_inv hx.1.1)
    have hs : v.2 = x := congrArg Prod.snd he
    have he' : v = (γ x,x) := Prod.ext rfl hs
    exact ⟨he',he' ▸ he⟩
  refine ⟨⟨U,hU,hpU,(fun _ h ↦ h.1.2.2),N,hNo,hN1,γ,
    hγ.mono inter_subset_left,(fun _ h ↦ h.2),?_,?_,?_⟩⟩
  · intro x hx
    have h := hdΩ (d.map_target hx.1.1)
    have h' : (γ x,x) ∈ Ω := (hCycle x hx).1 ▸ h
    exact h'
  · intro x hx
    exact congrArg Prod.fst (hCycle x hx).2
  · intro x hx g hg hEq
    have hgD : (g,x) ∈ d.source := hRect ⟨hg,hx.1.2.1⟩
    have hF : d (g,x) = t x := (hdEq hgD).trans (Prod.ext hEq rfl)
    have h := d.left_inv hgD
    rw [hF] at h
    exact (congrArg Prod.fst h).symm

end CannasHarness.Smooth.Ch24FiniteSlice
