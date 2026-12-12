import CannasHarness.Chapter30ActualRegularBookFiniteOrbitGerm
import CannasHarness.Chapter30ActualFiniteSliceOrbitCover

/-! Connect the genuine original regular Hamiltonian product germ
to its actual finite quotient covering over an invariant open
footprint. No supplied transverse slice, model product germ or
orbit-fiber relation is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30FiniteStabilizerChart
open Ch30FiniteCoverVolume

variable {G D E M : Type*} [CommGroup G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

/-- Pull the finite linear action from the original chart inverse
back to the literal kernel subtype. -/
@[reducible]
def actualBookRegularSliceAction (ψ : SmoothAction D G E M) (p : M) :
    letI := actualBookRegularAction ψ
    (A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=E) p) → MulAction (ψ.stabilizer p) A.slice := by
  letI := actualBookRegularAction ψ
  intro A
  exact A.nativeAction (fun a=>ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id))

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [T2Space M]

/-- For the literal book Hamiltonian action at a regular point
with finite stabilizer, obtain the actual invariant-open finite
orbit covering, rather than postulating a tube or quotient. -/
theorem exists_actual_book_regular_finite_orbit_cover
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) [Fintype (ψ.stabilizer p)]
    (hR : Surjective (mfderiv IE Iμ μ p : E→L[ℝ]TD)) :
    letI := actualBookRegularAction ψ
    ∃ A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=E) p,
      letI aS := actualBookRegularSliceAction ψ p A
      letI : SMul (ψ.stabilizer p) A.slice := aS.toSMul
      ∃ (W : Set A.slice)
        (hInv : ∀ (a : ψ.stabilizer p) (x : A.slice),a•x∈W ↔ x∈W),
        IsOpen W ∧ A.origin∈W ∧
        IsOpen (actualSliceOrbitImage (G:=G) A.inclusion W) ∧
        (∀ g : G,ψ.action g p∈actualSliceOrbitImage (G:=G) A.inclusion W) ∧
        (letI := actualFiniteSliceDeckAction (ψ.stabilizer p) W hInv
         IsQuotientCoveringMap (actualSliceOrbitProjection (G:=G) A.inclusion W) (ψ.stabilizer p)) := by
  letI aM := actualBookRegularAction ψ
  letI : ContinuousSMul G M := ⟨ψ.smooth.continuous⟩
  obtain ⟨A,C,hC,hEq⟩ := exists_actual_book_regular_finite_orbit_germ ψ w μ hμ p hR
  letI aS := actualBookRegularSliceAction ψ p A
  letI : SMul (ψ.stabilizer p) A.slice := aS.toSMul
  letI : ContinuousConstSMul (ψ.stabilizer p) A.slice := ⟨A.actionPoint_continuous⟩
  letI : ProperSpace A.normal := FiniteDimensional.proper ℝ _
  letI : LocallyCompactSpace A.slice := (A.slice).2.locallyCompactSpace
  have hStab : ψ.stabilizer p=MulAction.stabilizer G (A.inclusion A.origin) := by
    rw [A.inclusion_origin]
    rfl
  have hFix : ∀ a : ψ.stabilizer p,a•A.origin=A.origin := A.actionPoint_origin
  have hEquiv (a : ψ.stabilizer p) (x : A.slice) : A.inclusion (a•x)=a.val • A.inclusion x :=
    A.inclusion_equivariant a x
  have ho : ((1:G),A.origin)∈C.toOpenPartialHomeomorph.source := hC
  have he : EqOn (actualSliceOrbitProduct (G:=G) A.inclusion) C.toOpenPartialHomeomorph
      C.toOpenPartialHomeomorph.source := hEq
  obtain ⟨W,hInv,hW,hz,hO,hCov⟩ := exists_actual_finite_slice_original_orbit_cover
    (ψ.stabilizer p) A.inclusion A.inclusion_smooth.continuous A.origin hStab hFix hEquiv
      C.toOpenPartialHomeomorph ho he
  refine ⟨A,W,hInv,hW,hz,hO,?_,hCov⟩
  intro g
  refine ⟨(g,A.origin),⟨mem_univ _,hz⟩,?_⟩
  change ψ.action g (A.inclusion A.origin)=ψ.action g p
  rw [A.inclusion_origin]

#print axioms exists_actual_book_regular_finite_orbit_cover
end CannasHarness.Smooth.Ch30FiniteStabilizerChart
