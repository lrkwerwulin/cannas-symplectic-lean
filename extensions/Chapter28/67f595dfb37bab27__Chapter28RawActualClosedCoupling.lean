import CannasHarness.Chapter28ActualCouplingTwoFormSymmetry

/-! Raw original Hamiltonian input constructs a genuine native smooth,
closed, full-H invariant source two-form with the exact signed coupling
formula. It does NOT assert basicness, nondegeneracy modulo dpi,
associated descent, or nonlinear orbit normal form. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RawActualClosedCoupling
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28ActualCouplingTwoFormSymmetry
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

/-- No closed candidate/source form, connection, H atlas, invariant W,
quadratic momentum, basicness or normal-form witness is supplied. The
output is explicitly the proved signed source-form stage only. -/
theorem exists_raw_actual_closed_coupling_source
    (ψ : SmoothAction D G E M) (p : M)
    (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt) (hn : (omega p).Nondegenerate)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = omega p u v)
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt IE 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), omega p (mfderiv ID IE (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv IE 𝓘(ℝ,ℝ) (Hμ a) p v) :
    ∃ (F : ActualOrbitLocalFactorization ψ p) (S : ActualCanonicalOrbitFiber ψ p (omega p)),
      letI := nativeProductChartedSpace (D := D) (G := G)
        (S := (nativeKernelAnnihilator (ψ := ψ) (p := p)) × S.W)
      Form.IsSmooth (actualProductCouplingTwoForm S.W F (omega p)) ∧
      Form.IsClosed (actualProductCouplingTwoForm S.W F (omega p)) ∧
      (∀ h : ↥(ψ.stabilizer p),
        Form.pullback (actualBalancedSourceMap S.W S.slice_invariant h)
          (actualProductCouplingTwoForm S.W F (omega p)) = actualProductCouplingTwoForm S.W F (omega p)) ∧
      actualProductCouplingTwoForm S.W F (omega p) = actualProductSliceTwoForm S.W (omega p) -
        Form.exteriorDerivative (actualProductCouplingPotential F S.W (omega p)) ∧
      (∀ F' : ActualOrbitLocalFactorization ψ p,
        actualProductCouplingTwoForm S.W F (omega p) = actualProductCouplingTwoForm S.W F' (omega p)) := by
  obtain ⟨F⟩ := exists_actual_original_orbit_local_factorization ψ p
  obtain ⟨S⟩ := exists_raw_actual_canonical_orbit_fiber ψ p omega ha hn homega Hμ hdμ hinv hHam
  have hSC := actualProductCouplingTwoForm_smooth_closed S.W F (omega p) S.slice_invariant
  refine ⟨F,S,hSC.1,hSC.2,?_,actualProductCouplingTwoForm_formula S.W F (omega p) S.slice_invariant,?_⟩
  · intro h
    exact actualProductCouplingTwoForm_full_H S.W S.slice_invariant F omega homega h
  · intro F'
    exact actualProductCouplingTwoForm_independent S.W F F' (omega p)

end CannasHarness.Chapter28RawActualClosedCoupling
