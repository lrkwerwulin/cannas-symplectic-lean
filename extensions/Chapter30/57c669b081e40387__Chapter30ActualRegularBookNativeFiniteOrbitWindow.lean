import CannasHarness.Chapter30ActualNativeFiniteOrbitWindow
import CannasHarness.Chapter30ActualRegularBookFiniteOrbitCover

/-! The original regular Hamiltonian point yields an actual
finite-stabilizer native covering without any supplied slice,
native covering, orbit germ, or orbit embedding. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30FiniteStabilizerChart
open Ch30ActualNativeOrbitWindow

variable {G D E M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

theorem exists_actual_book_regular_native_finite_orbit_window
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) [Fintype (ψ.stabilizer p)]
    (hR : Surjective (mfderiv IE Iμ μ p : E→L[ℝ]TD))
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) :
    letI := actualBookRegularAction ψ
    ∃ A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=E) p,
      letI := actualBookRegularSliceAction ψ p A
      ActualNativeFiniteOrbitWindowExists (D:=D) (E:=A.normal) (F:=E) (ψ.stabilizer p)
        A.inclusion A.origin := by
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
  have hC' : ∃ P : PartialDiffeomorph ((ID).prod 𝓘(ℝ,A.normal)) IE (G×A.slice) M ∞,
      ((1:G),A.origin)∈P.source ∧ EqOn A.orbitProduct P P.source := by
    rw [←modelWithCornersSelf_prod]
    exact ⟨C,hC,hEq⟩
  obtain ⟨P,hPc,hPe⟩ := hC'
  refine ⟨A,exists_actual_native_finite_slice_orbit_window (ψ.stabilizer p)
    A.inclusion A.inclusion_smooth.continuous A.origin hStab A.actionPoint_origin
    A.inclusion_equivariant hmul ψ.smooth P hPc hPe⟩

#print axioms exists_actual_book_regular_native_finite_orbit_window
end CannasHarness.Smooth.Ch30FiniteStabilizerChart
