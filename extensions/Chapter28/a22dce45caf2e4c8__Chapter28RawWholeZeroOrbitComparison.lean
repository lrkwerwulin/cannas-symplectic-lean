import CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison
import CannasHarness.Chapter28NativeTwoBilinear
import CannasHarness.Chapter28RawCanonicalAssociatedModel

/-! Strict original native symplectic-form entry. Even the original
bilinear field/alternation/nondegeneracy are derived internally; the
ENTIRE ambient zero-orbit tensor equality is an OUTPUT. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RawWholeZeroOrbitComparison
open CannasHarness.Smooth
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28SameCanonicalNormalChart
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28CanonicalAssociatedSymplecticModel
open CannasHarness.Chapter28CanonicalAnnSymplecticPullback
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison
open CannasHarness.Chapter28NativeTwoBilinear
attribute [local instance] CannasHarness.Chapter28RawCanonicalAssociatedModel.annSourceCharts
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

/-- Raw original native symplectic form, compact abelian action and
pointwise Hamiltonian data CONSTRUCT an actual canonical model with
FULL ann-product pullback and WHOLE ambient native original-form equality
at EVERY zero-orbit point. No matching/splitting/form/quotient witness is
an input. No nonlinear neighborhood equality is asserted. -/
theorem exists_raw_native_whole_zero_orbit_comparison
    (ψ : SmoothAction D G E M) (p : M) (eta : SymplecticForm E M)
    (hPres : ∀ (g : G) (u v : E), eta.form (ψ.action g p)
      ![mfderiv IE IE (ψ.action g) p u,mfderiv IE IE (ψ.action g) p v] = eta.form p ![u,v])
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt IE 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), eta.form p ![mfderiv ID IE (fun g : G ↦ ψ.action g p) 1 a,v] =
      mfderiv IE 𝓘(ℝ,ℝ) (Hμ a) p v) :
    ∃ (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
      (C : ActualStabilizerTransverseChart ψ p
        (mfderiv ID IE (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
      (T : ActualTopologicalAssociatedTube ψ p C) (R : UniformOrbitProduct T),
      letI := tubeChartedSpace T
      letI := tube_isManifold T
      ∃ Ω : SymplecticForm E (TubeQuotient T),
        (Form.pullback (E := D×((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W))
          (F := E) (annProductProjection S (originalFormBilinear_nondegenerate eta.form eta.isSymplectic.2.2 p) C T) Ω.form =
            fun z ↦ actualProductCouplingTwoForm S.W R.factorization (originalFormBilinear eta.form p)
              (annProductInclusion S (originalFormBilinear_nondegenerate eta.form eta.isSymplectic.2.2 p) C T z)) ∧
        ∀ (q : TubeQuotient T), q ∈ zeroOrbit T →
          Ω.form q = Form.pullback (E := E) (F := E) (originalTubeMap T) eta.form q := by
  let omega : M → LinearMap.BilinForm ℝ E := originalFormBilinear eta.form
  have ha : (omega p).IsAlt := originalFormBilinear_isAlt eta.form p
  have hn : (omega p).Nondegenerate := originalFormBilinear_nondegenerate eta.form eta.isSymplectic.2.2 p
  have homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = omega p u v := by
    intro g u v
    exact (originalFormBilinear_apply eta.form (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v)).trans
        ((hPres g u v).trans (originalFormBilinear_apply eta.form p u v).symm)
  have hHamB : ∀ (a : D) (v : E), omega p (mfderiv ID IE (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv IE 𝓘(ℝ,ℝ) (Hμ a) p v := by
    intro a v
    exact (originalFormBilinear_apply eta.form p (mfderiv ID IE (fun g : G ↦ ψ.action g p) 1 a) v).trans (hHam a v)
  obtain ⟨S⟩ := exists_raw_actual_canonical_orbit_fiber ψ p omega ha hn homega Hμ hdμ hinv hHamB
  obtain ⟨C,⟨T0⟩⟩ := exists_same_canonical_normal_topological_tube S
  obtain ⟨T,_,_,⟨R⟩⟩ := exists_actual_uniform_associated_subtube ψ p C T0 rfl
  refine ⟨S,C,T,R,?_⟩
  letI := tubeChartedSpace T
  letI := tube_isManifold T
  refine ⟨canonicalAssociatedSymplecticForm S hn C T R.factorization omega rfl ha homega R,
    canonicalAssociatedSymplecticForm_ann_pullback S hn C T R.factorization omega rfl ha homega R,?_⟩
  intro q hq
  exact canonicalAssociatedSymplecticForm_zero_native_pullback omega S hn C T R.factorization ha homega R
    eta.form (fun g u v ↦ (originalFormBilinear_apply eta.form (ψ.action g p) u v).symm) q hq

end CannasHarness.Chapter28RawWholeZeroOrbitComparison
