import CannasHarness.Chapter30MarkedRelativeMoserField
import CannasHarness.Chapter30MarkedAffineClosedDifferencePrimitive

/-! Integrate the exact bc828 predecessor geometrically (not an
ODE integration): on the actual represented invariant affine
source use its true signed difference and signed primitive. The
buffered common time window, true joint inverse and solved
vector with its whole relative joint first jet are conclusions. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped ContDiff Topology

variable {E N N' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup N'] [NormedSpace ℝ N']
local notation "X" => (E × N)
local notation "Y" => (E × N')
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Two'" => (Y [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)
local notation "Clock" => (X × ℝ)

section Action
variable {G : Type*} [Group G]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "R" => (splitLinearRepresentation ρ η)
local notation "K" => (Icc (-1:ℝ) 2)

/-- The canonical domains are literal defs, not supplied sets: the
radial core of the original comparison source, its open invertible
joint locus, and that locus's common buffered-clock spatial core. -/
structure MarkedActualMoserPencilData (O : Set X) (B δ : X → Two) (α : X → Cov) : Prop where
  jointOpen : IsOpen (markedPencilLocus B δ (markedRadialCore O))
  commonOpen : IsOpen (markedCompactClockCore (markedPencilLocus B δ (markedRadialCore O)) K)
  commonSubset : markedCompactClockCore (markedPencilLocus B δ (markedRadialCore O)) K ⊆ O
  commonMark : ∀ x : E, (x,(0:N)) ∈
    markedCompactClockCore (markedPencilLocus B δ (markedRadialCore O)) K ↔ (x,(0:N)) ∈ O
  commonInvariant : ∀ g : G, MapsTo (R g)
    (markedCompactClockCore (markedPencilLocus B δ (markedRadialCore O)) K)
    (markedCompactClockCore (markedPencilLocus B δ (markedRadialCore O)) K)
  commonClock : markedCompactClockCore (markedPencilLocus B δ (markedRadialCore O)) K ×ˢ K ⊆
    markedPencilLocus B δ (markedRadialCore O)
  pencilSmooth : ContDiffOn ℝ ∞ (markedAffinePencil B δ) (markedPencilLocus B δ (markedRadialCore O))
  pencilClosed : ∀ (p : X) (t : ℝ), (p,t) ∈ markedPencilLocus B δ (markedRadialCore O) →
    markedExteriorTwo (fun q => markedAffinePencil B δ (q,t)) p = 0
  inverseSmooth : ContDiffOn ℝ ∞ (markedPencilInverse B δ) (markedPencilLocus B δ (markedRadialCore O))
  fieldSmooth : ContDiffOn ℝ ∞ (markedRelativeMoserVector B δ α) (markedPencilLocus B δ (markedRadialCore O))
  fieldEquation : ∀ (p : X) (t : ℝ), (p,t) ∈ markedPencilLocus B δ (markedRadialCore O) → ∀ v : X,
    markedAffinePencil B δ (p,t) ![markedRelativeMoserVector B δ α (p,t),v] = -α p v
  fieldCovariance : ∀ (g : G) (p : X) (t : ℝ), (p,t) ∈ markedPencilLocus B δ (markedRadialCore O) →
    markedRelativeMoserVector B δ α (R g p,t) = R g (markedRelativeMoserVector B δ α (p,t))
  markJet : ∀ (x : E) (t : ℝ), (x,(0:N)) ∈ O →
    markedRelativeMoserVector B δ α ((x,0),t) = 0 ∧
      HasFDerivAt (markedRelativeMoserVector B δ α) (0 : Clock →L[ℝ] X) ((x,0),t)

variable (η' : G →* N' ≃L[ℝ] N')
local notation "R'" => (splitLinearRepresentation ρ η')
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ N]

/-- The buffer and the actual signed inverse-contraction field on
the original represented invariant affine chart. The original B₀
is required to be nondegenerate only on the marked slice. Neither
δ nor a primitive, inverse, field, clock domain or marked derivative
is supplied. No off-slice comparison or flow is concluded. -/
theorem actual_affine_window_smooth_relative_moser_pencil
    (A : E → X ≃L[ℝ] Y) (e : OpenPartialHomeomorph X Y)
    (he : (e : X → Y) = markedAffineJet A)
    (hs : ContDiffOn ℝ ∞ e e.source)
    (hinv : ∀ g : G, MapsTo (R g) e.source e.source)
    (heq : ∀ (g : G) (p : X), p ∈ e.source → e (R g p) = R' g (e p))
    (B₀ : X → Two) (B₁ : Y → Two')
    (h₀ : ContDiffOn ℝ ∞ B₀ e.source) (h₁ : ContDiffOn ℝ ∞ B₁ e.target)
    (hc₀ : ∀ p ∈ e.source, markedExteriorTwo B₀ p = 0)
    (hc₁ : ∀ p ∈ e.target, markedExteriorTwo B₁ p = 0)
    (h₀inv : ∀ (g : G) (p : X), p ∈ e.source → ∀ u v : X, B₀ (R g p) ![R g u,R g v] = B₀ p ![u,v])
    (h₁inv : ∀ (g : G) (q : Y), q ∈ e.target → ∀ u v : Y, B₁ (R' g q) ![R' g u,R' g v] = B₁ q ![u,v])
    (hMark : ∀ x : E, (x,(0:N)) ∈ e.source →
      ContDiffAt ℝ ∞ (fun y => (A y : X →L[ℝ] Y)) x ∧
      (∀ t : E, A x (t,0) = (t,0)) ∧
      (B₁ (x,0)).compContinuousLinearMap (A x : X →L[ℝ] Y) = B₀ (x,0))
    (hnd : ∀ x : E, (x,(0:N)) ∈ e.source → markedTwoLeftNondegenerate (B₀ (x,0))) :
    let δ := markedTwoDifference e B₀ B₁
    MarkedActualMoserPencilData ρ η e.source B₀ δ (markedRadialPrimitive δ) := by
  let δ := markedTwoDifference e B₀ B₁
  let U := markedRadialCore e.source
  let α := markedRadialPrimitive δ
  let D := markedPencilLocus B₀ δ U
  obtain ⟨hd,hc,hz,hδinv⟩ := actual_affine_window_closed_relative_difference ρ η η' A e
    he hs hinv heq B₀ B₁ h₀ h₁ hc₀ hc₁ h₀inv h₁inv hMark
  obtain ⟨hU,hsub,hα,_,hMarkα,hαinv⟩ := actual_affine_window_invariant_relative_primitive ρ η η' A e
    he hs hinv heq B₀ B₁ h₀ h₁ hc₀ hc₁ h₀inv h₁inv hMark
  have hUi : ∀ g : G, MapsTo (R g) U U :=
    fun g => markedRadialCore_split_invariant ρ η e.source hinv g
  have hBU : ContDiffOn ℝ ∞ B₀ U := h₀.mono hsub
  have hdU : ContDiffOn ℝ ∞ δ U := hd.mono hsub
  have hBUinv (g : G) (p : X) (hp : p ∈ U) (u v : X) := h₀inv g p (hsub hp) u v
  have hδUinv (g : G) (p : X) (hp : p ∈ U) (u v : X) := hδinv g p (hsub hp) u v
  have hZ (x : E) (hx : (x,(0:N)) ∈ U) : δ (x,0) = 0 := hz x (hsub hx)
  have hND (x : E) (hx : (x,(0:N)) ∈ U) := hnd x (hsub hx)
  obtain ⟨hD,hW,hWU,hWR,hWi,hDW⟩ :=
    markedAffineUniformBufferedPencil ρ η hU hBU hdU hUi hBUinv hδUinv hZ hND
  refine ⟨hD,hW,hWU.trans hsub,fun x => (hWR x).trans (markedRadialCore_mark_iff e.source x),hWi,hDW,
    (markedAffinePencil_smoothOn hBU hdU).mono inter_subset_left,?_,
    markedPencilInverse_smoothOn hBU hdU,markedRelativeMoserVector_smoothOn hBU hdU hα,
    fun p t hp => markedRelativeMoserVector_contraction B₀ δ α (U := U) (p := p) (t := t) hp,
    fun g p t hp => markedRelativeMoserVector_equivariant ρ η hUi hBUinv hδUinv hαinv g (p := p) (t := t) hp,
    ?_⟩
  · intro p t hp
    have hp' : p ∈ U := hp.1.1
    have hBd := ((hBU p hp').contDiffAt (hU.mem_nhds hp')).differentiableAt (by simp)
    have hδd := ((hdU p hp').contDiffAt (hU.mem_nhds hp')).differentiableAt (by simp)
    rw [markedAffinePencil_exterior t hBd hδd,hc₀ p (hsub hp'),hc p (hsub hp'),smul_zero,add_zero]
  · intro x t hx
    have hu : (x,(0:N)) ∈ U := (markedRadialCore_mark_iff e.source x).2 hx
    have hp : (((x,0):X),t) ∈ D := by
      refine ⟨⟨hu,mem_univ _⟩,?_⟩
      change (markedTwoContract (B₀ (x,0)+t • δ (x,0))).IsInvertible
      rw [hZ x hu,smul_zero,add_zero]
      exact (markedTwoLeftNondegenerate_iff _).1 (hnd x hx)
    exact ⟨markedRelativeMoserVector_zero B₀ δ α (hMarkα x hx).1,
      markedRelativeMoserVector_jointZeroDerivative hU hBU hdU hp (hMarkα x hx).1 (hMarkα x hx).2⟩

end Action
end Cannas.ActualCoisotropicAffine
