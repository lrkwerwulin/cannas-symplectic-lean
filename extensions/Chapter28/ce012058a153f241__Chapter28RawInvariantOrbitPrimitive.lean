import CannasHarness.Chapter28InvariantOriginalOrbitPrimitive

/-! Raw original Hamiltonian input constructs an actual invariant
relative primitive on a genuine native associated tube. No tube,
contraction, primitive, normal form, or quotient atlas is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RawInvariantOrbitPrimitive
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27RegularMomentKernel
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28RadialActionNativeDerivatives
open CannasHarness.Chapter28ActualRelativeCandidateInvariance
open CannasHarness.Chapter28FlatActualOrbitHomotopy
open CannasHarness.Chapter28OriginalTubeRelativePrimitive
open CannasHarness.Chapter28InvariantOriginalOrbitPrimitive
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,D)

/-- RAW entry: the original symplectic action and native Hamiltonian
identities construct all of C,P and the explicit native integral α.
The conclusion includes actual smoothness, dα=Φ*η, full ambient fibre
vanishing on the original orbit, and actual G invariance. This does NOT
construct a canonical minimal-coupling form or symplectic normal form. -/
theorem exists_raw_original_invariant_relative_primitive
    (ψ : SmoothAction D G E M) (p : M) (eta : SymplecticForm E M)
    (hPreserve : ∀ (a : G) (x : M) (u v : E),
      eta.form (ψ.action a x) ![mfderiv I I (ψ.action a) x u,mfderiv I I (ψ.action a) x v] = eta.form x ![u,v])
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt I 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), Form.eval₂ eta.form p (mfderiv J I (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv I 𝓘(ℝ,ℝ) (Hμ a) p v) :
    let L := (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range
    ∃ (N : Submodule ℝ E) (C : ActualStabilizerTransverseChart ψ p L N)
      (P : ActualRadialOrbitTube ψ p C),
      letI := tubeChartedSpace P.tube
      let alpha := flatOrbitIntegral P (actualTubeOriginalForm P eta)
      Form.IsSmoothOn alpha univ ∧
      (∀ q, Form.exteriorDerivative alpha q = actualTubeOriginalForm P eta q) ∧
      (∀ q ∈ zeroOrbit P.tube, alpha q = 0) ∧
      (∀ (a : G) (q : TubeQuotient P.tube),
        oneFormPullback (nativeActionDifferential P.tube a q) (alpha (quotientAction P.tube a q)) = alpha q) := by
  let omega := nativeBilin eta
  have ha : (omega p).IsAlt := by
    intro v
    change nativeBilin eta p v v = 0
    rw [nativeBilin_apply]
    exact (eta.form p).toAlternatingMap.map_eq_zero_of_eq ![v,v]
      (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)
  have hl : ∀ u, (∀ v, omega p u v = 0) → u = 0 := by
    intro u hu
    apply eta.isSymplectic.2.2 p u
    intro v
    exact (nativeBilin_apply eta p u v).symm.trans (hu v)
  have hn : (omega p).Nondegenerate := by
    refine ⟨hl,?_⟩
    intro v hv
    apply hl v
    intro u
    exact neg_eq_zero.mp ((ha.neg_eq v u).trans (hv u))
  have ho : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv I I (ψ.action g) p u) (mfderiv I I (ψ.action g) p v) = omega p u v := by
    intro g u v
    simpa only [omega,nativeBilin_apply,Form.eval₂] using hPreserve g p u v
  have hh : ∀ (a : D) (v : E), omega p (mfderiv J I (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv I 𝓘(ℝ,ℝ) (Hμ a) p v := by
    intro a v
    simpa only [omega,nativeBilin_apply] using hHam a v
  obtain ⟨N,C,⟨P⟩⟩ := exists_raw_hamiltonian_radial_orbit_tube ψ p omega ha hn ho Hμ hdμ hinv hh
  have hOriginal : ∀ (g : G) (u v : E), Form.eval₂ eta.form (ψ.action g p)
      (mfderiv I I (ψ.action g) p u) (mfderiv I I (ψ.action g) p v) = Form.eval₂ eta.form p u v := by
    intro g u v
    exact hPreserve g p u v
  have h := original_form_actual_relative_primitive P eta hOriginal Hμ hdμ hinv hHam
  exact ⟨N,C,P,h.1,h.2.1,h.2.2,original_flat_primitive_invariant P eta hPreserve⟩
end CannasHarness.Chapter28RawInvariantOrbitPrimitive
