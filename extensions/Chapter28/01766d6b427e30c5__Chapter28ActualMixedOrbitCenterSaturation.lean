import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.OpenPartialHomeomorph.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology BigOperators
namespace CannasHarness.Chapter28ActualMixedOrbitCenterSaturation

variable {G J K V M : Type} [Fintype K] [TopologicalSpace G] [CompactSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]

abbrev SignedCell (G J K:Type) := G×((J→ℝ)×(K→ℂ))

/-- The zero section from the actual angular factor is kept in the
specified chart; it is not the whole level as an assumption. -/
def actualCenterAxis (g:G) : SignedCell G J K := (g,0,0)

variable (C : OpenPartialHomeomorph (SignedCell G J K) M)
variable (μ : M→(V→L[ℝ]ℝ)) (p:M)
variable (b : G→M) (hB : ∀g:G,C (actualCenterAxis (J:=J) (K:=K) g)=b g)
variable (hAxis : ∀g:G,actualCenterAxis (J:=J) (K:=K) g∈C.source)
variable (f : J→V) (u : (K→ℤ)→V) (γ : ℝ) (hγ : 0<γ)
variable (hInv : ∀g:G,μ (b g)=μ p)
variable (hFree : ∀ z∈C.source,∀j:J,μ (C z) (f j)-μ p (f j)=z.2.1 j)
variable (hWeight : ∀ z∈C.source,∀a:K→ℤ,
  μ (C z) (u a)-μ p (u a)=-(γ*∑ i:K,(a i:ℝ)*Complex.normSq (z.2.2 i)))

omit [CompactSpace G] [T2Space M] [CompactSpace M] in
include hB hAxis hγ hInv hFree hWeight in
/-- The actual mixed free momentum and negative squared complex
weights force a point of the *original* central fiber in the true
chart target to sit on its actual zero orbit. -/
theorem actualMixedChart_centerFiber_eq :
    (μ ⁻¹' {μ p})∩C.target=range b := by
  classical
  ext x
  constructor
  · rintro ⟨hx,hU⟩
    have hμx : μ x=μ p := hx
    let z : SignedCell G J K := C.symm x
    have hz : z∈C.source := C.map_target hU
    have he : C z=x := C.right_inv hU
    have hf0 : z.2.1=0 := by
      funext j
      have h := hFree z hz j
      rw [he,hμx,sub_self] at h
      exact h.symm
    have hw0 : z.2.2=0 := by
      funext i
      let a : K→ℤ := Pi.single i 1
      have h := hWeight z hz a
      rw [he,hμx,sub_self] at h
      have hR : (∑ k:K,(a k:ℝ)*Complex.normSq (z.2.2 k))=
          Complex.normSq (z.2.2 i) := by
        rw [Finset.sum_eq_single i]
        · simp [a]
        · intro k _ hk; simp [a,Pi.single_eq_of_ne hk]
        · simp
      rw [hR] at h
      apply Complex.normSq_eq_zero.mp
      exact (mul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_left hγ.ne'
    have hz0 : z=actualCenterAxis z.1 := Prod.ext rfl (Prod.ext hf0 hw0)
    exact ⟨z.1,(hB z.1).symm.trans ((congrArg C hz0).symm.trans he)⟩
  · rintro ⟨g,rfl⟩
    refine ⟨hInv g,?_⟩
    rw [←hB]
    exact C.map_source (hAxis g)

omit [CompactSpace M] in
include hB hAxis hγ hInv hFree hWeight in
/-- The whole original central fiber equals the actual embedded
zero orbit, by preconnectedness of that ORIGINAL attained fiber.
No formula for points outside the chart is assumed. -/
theorem actualMixedChart_wholeCenterFiber_eq
    (g₀:G) (hp : b g₀=p) (hConn : IsPreconnected (μ ⁻¹' {μ p})) :
    μ ⁻¹' {μ p}=range b := by
  let F : Set M := μ ⁻¹' {μ p}
  let O : Set F := Subtype.val ⁻¹' (range b)
  letI : PreconnectedSpace F := isPreconnected_iff_preconnectedSpace.mp hConn
  have hb : Continuous b := by
    have hS : Continuous (actualCenterAxis (G:=G) (J:=J) (K:=K)) :=
      continuous_id.prodMk (continuous_const.prodMk continuous_const)
    have hc := C.continuousOn.comp_continuous hS hAxis
    change Continuous (fun g:G↦C (actualCenterAxis (J:=J) (K:=K) g)) at hc
    have he : (fun g:G↦C (actualCenterAxis (J:=J) (K:=K) g))=b := funext hB
    rwa [he] at hc
  have hO : O=(Subtype.val : F→M) ⁻¹' C.target := by
    ext x
    change x.val∈range b ↔ x.val∈C.target
    rw [←actualMixedChart_centerFiber_eq C μ p b hB hAxis f u γ hγ hInv hFree hWeight]
    exact ⟨fun h↦h.2,fun h↦⟨x.property,h⟩⟩
  have hOpen : IsOpen O := hO.symm ▸ C.open_target.preimage continuous_subtype_val
  have hClosed : IsClosed O := (isCompact_range hb).isClosed.preimage continuous_subtype_val
  have hP : (⟨p,rfl⟩:F)∈O := ⟨g₀,hp⟩
  have hAll := (show IsClopen O from ⟨hClosed,hOpen⟩).eq_univ ⟨⟨p,rfl⟩,hP⟩
  ext x
  constructor
  · intro hx
    have hmem : (⟨x,hx⟩:F)∈O := hAll.symm ▸ mem_univ _
    exact hmem
  · rintro ⟨g,rfl⟩
    exact hInv g

include hB hAxis hγ hInv hFree hWeight in
/-- On a real open neighborhood of the same original attained
value, every original preimage lies in the actual signed chart. -/
theorem actualMixedChart_saturatedMomentNeighborhood
    (g₀:G) (hp : b g₀=p) (hConn : IsPreconnected (μ ⁻¹' {μ p}))
    (hμ : Continuous μ) :
    ∃ S:Set (V→L[ℝ]ℝ),IsOpen S∧μ p∈S∧μ ⁻¹' S⊆C.target := by
  let S := (μ '' C.targetᶜ)ᶜ
  have hWhole := actualMixedChart_wholeCenterFiber_eq C μ p b hB hAxis f u γ hγ hInv hFree hWeight g₀ hp hConn
  have hT (m:M) (hm:μ m=μ p) : m∈C.target := by
    have hf : m∈μ ⁻¹' {μ p} := hm
    rw [hWhole] at hf
    obtain ⟨g,rfl⟩ := hf
    rw [←hB]
    exact C.map_source (hAxis g)
  refine ⟨S,(hμ.isClosedMap _ C.open_target.isClosed_compl).isOpen_compl,?_,?_⟩
  · rintro ⟨m,hm,hm'⟩
    exact hm (hT m hm')
  · intro m hm
    by_contra hc
    exact hm ⟨m,hc,rfl⟩

end CannasHarness.Chapter28ActualMixedOrbitCenterSaturation

