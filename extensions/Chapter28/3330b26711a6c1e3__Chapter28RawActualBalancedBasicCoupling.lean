import CannasHarness.Chapter28ActualClosedCouplingHorizontal

/-! Raw original compact-abelian Hamiltonian data constructs the
closed invariant coupling source together with genuine full-H orbit
curves whose native tangents are annihilated by Omega. No quotient
kernel/radical equality or nonlinear normal form is supplied/claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RawActualBalancedBasicCoupling
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28ActualCouplingTwoFormSymmetry
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28ActualBalancedKernelTangent
open CannasHarness.Chapter28ActualClosedCouplingHorizontal
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

/-- Genuine raw-input construction of native stabilizer horizontality.
F,W,full-H invariance,curves,native tuple and Omega-nullness are outputs,
not assumptions. This is NOT an associated nondegenerate-model theorem. -/
theorem exists_raw_actual_balanced_basic_coupling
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
      (∀ (b : nativeOrbitKernel (ψ := ψ) (p := p))
          (z : G×((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W)),
        actualBalancedKernelCurve F S.W S.slice_invariant b z 0 = z ∧
        ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D×((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W)) ∞
          (actualBalancedKernelCurve F S.W S.slice_invariant b z) 0 ∧
        mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D×((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W))
          (actualBalancedKernelCurve F S.W S.slice_invariant b z) 0 (1 : ℝ) =
            actualBalancedKernelTangent F S.W S.slice_invariant b z ∧
        (∀ v : D×((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W),
          actualProductCouplingTwoForm S.W F (omega p) z
            ![actualBalancedKernelTangent F S.W S.slice_invariant b z,v] = 0)) := by
  obtain ⟨F⟩ := exists_actual_original_orbit_local_factorization ψ p
  obtain ⟨S⟩ := exists_raw_actual_canonical_orbit_fiber ψ p omega ha hn homega Hμ hdμ hinv hHam
  have hSC := actualProductCouplingTwoForm_smooth_closed S.W F (omega p) S.slice_invariant
  refine ⟨F,S,hSC.1,hSC.2,?_,?_⟩
  · intro h
    exact actualProductCouplingTwoForm_full_H S.W S.slice_invariant F omega homega h
  · intro b z
    refine ⟨actualBalancedKernelCurve_zero F S.W S.slice_invariant b z,
      actualBalancedKernelCurve_smoothAt F S.W S.slice_invariant b z,
      actualBalancedKernelCurve_native_jet F S.W S.slice_invariant b z,?_⟩
    intro v
    exact actualProductCouplingTwoForm_vertical F S.W S.slice_invariant omega ha homega b z v

end CannasHarness.Chapter28RawActualBalancedBasicCoupling
