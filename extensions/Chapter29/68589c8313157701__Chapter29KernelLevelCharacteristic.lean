import CannasHarness.Chapter29KernelHamiltonianTensor
import CannasHarness.Chapter29ActualKernelMomentRegularValue

/-! Actual standard-form characteristic spaces of original moment
levels. The kernel is the native Frechet kernel, not a presumed
level-manifold tangent bundle. Original actual regularity is reused. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
namespace CannasHarness.Chapter29KernelLevelCharacteristic
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29ActualKernelMomentRegularValue
open CannasHarness.Chapter29KernelHamiltonianTensor
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (s : Finset I)

/-- Actual algebraic flattening of the already constructed continuous
standard form; no arbitrary symplectic pairing is supplied. -/
def actualStandardOmegaFlat : (s→ℂ)→ₗ[ℝ]Module.Dual ℝ (s→ℂ) where
  toFun u := (actualComplexStandardOmega s u).toLinearMap
  map_add' u v := by ext w;simp
  map_smul' t u := by ext w;simp

theorem actualStandardOmegaFlat_injective : Function.Injective (actualStandardOmegaFlat s) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply actualComplexStandardOmega_nondegenerate s (u-v)
  intro w
  have h := congrArg (fun f : Module.Dual ℝ (s→ℂ) ↦ f w) huv
  change actualComplexStandardOmega s u w=actualComplexStandardOmega s v w at h
  rw [map_sub,sub_apply]
  exact sub_eq_zero.mpr h

theorem actualAlgebraicMomentDifferential_ker (z : s→ℂ) :
    (actualKernelMomentAlgebraicDifferential Gamma normal s z).ker=
      (actualKernelMomentDifferential Gamma normal s z).ker := by
  ext w
  change actualKernelMomentAlgebraicDifferential Gamma normal s z w=0 ↔
    actualKernelMomentDifferential Gamma normal s z w=0
  constructor <;> intro h <;> ext v
  · exact congrArg (fun f : Module.Dual ℝ (actualOriginalRealNormalMap Gamma normal s).ker ↦ f v) h
  · exact congrArg (fun f : (actualOriginalRealNormalMap Gamma normal s).ker→L[ℝ]ℝ ↦ f v) h

theorem actual_fundamental_flat_equals_moment_flip (z : s→ℂ)
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    actualStandardOmegaFlat s (actualKernelFundamental Gamma normal s z v)=
      (actualKernelMomentAlgebraicDifferential Gamma normal s z).flip v := by
  ext w
  exact actual_kernel_hamiltonian_identity Gamma normal s z w v

/-- Exact symplectic-orthogonal equality at EVERY ambient point.
Finite native duality derives the range, not a supplied characteristic
or orbit-tangent hypothesis. No regularity is needed for this identity. -/
theorem actual_moment_kernel_symplectic_orthogonal (z u : s→ℂ) :
    (∀w : s→ℂ,actualKernelMomentDifferential Gamma normal s z w=0→
      actualComplexStandardOmega s u w=0) ↔
        ∃v : (actualOriginalRealNormalMap Gamma normal s).ker,
          actualKernelFundamental Gamma normal s z v=u := by
  constructor
  · intro h
    have hAnn : actualStandardOmegaFlat s u∈
        (actualKernelMomentAlgebraicDifferential Gamma normal s z).ker.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro w hw
      apply h w
      rw [actualAlgebraicMomentDifferential_ker Gamma normal s z] at hw
      exact hw
    rw [LinearMap.dualAnnihilator_ker_eq_range_flip] at hAnn
    obtain ⟨v,hv⟩ := hAnn
    refine ⟨v,(actualStandardOmegaFlat_injective s) ?_⟩
    rw [actual_fundamental_flat_equals_moment_flip]
    exact hv
  · rintro ⟨v,rfl⟩ w hw
    rw [actual_kernel_hamiltonian_identity,hw]
    rfl

/-- The actual radical of omega0 restricted to the actual native
moment differential kernel, represented in ambient complex coordinates. -/
def actualKernelLevelCharacteristic (z : s→ℂ) : Submodule ℝ (s→ℂ) :=
  (actualKernelMomentDifferential Gamma normal s z).ker ⊓
    ((actualKernelMomentDifferential Gamma normal s z).ker.dualAnnihilator).comap
      (actualStandardOmegaFlat s)

theorem actual_kernel_characteristic_eq_fundamental_range (z : s→ℂ) :
    actualKernelLevelCharacteristic Gamma normal s z=
      (actualKernelFundamental Gamma normal s z).range := by
  ext u
  constructor
  · intro hu
    apply (actual_moment_kernel_symplectic_orthogonal Gamma normal s z u).mp
    intro w hw
    exact (Submodule.mem_dualAnnihilator _).mp hu.2 w hw
  · rintro ⟨v,rfl⟩
    refine ⟨actual_kernel_fundamental_tangent Gamma normal s z v,?_⟩
    change actualStandardOmegaFlat s (actualKernelFundamental Gamma normal s z v)∈
      (actualKernelMomentDifferential Gamma normal s z).ker.dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    change actualComplexStandardOmega s (actualKernelFundamental Gamma normal s z v) w=0
    rw [actual_kernel_hamiltonian_identity]
    rw [show actualKernelMomentDifferential Gamma normal s z w=0 from hw]
    rfl

/-- When native dnu is onto, the ACTUAL fundamental map is injective;
no infinitesimal freeness, orbit rank or characteristic-dimension
hypothesis is supplied. -/
theorem actual_fundamental_injective_of_moment_surjective (z : s→ℂ)
    (hSurj : Function.Surjective (actualKernelMomentDifferential Gamma normal s z)) :
    Function.Injective (actualKernelFundamental Gamma normal s z) := by
  letI : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
  have hAlgebraic : Function.Surjective (actualKernelMomentAlgebraicDifferential Gamma normal s z) := by
    intro f
    obtain ⟨w,hw⟩ := hSurj f.toContinuousLinearMap
    refine ⟨w,?_⟩
    ext v
    exact congrArg (fun g : (actualOriginalRealNormalMap Gamma normal s).ker→L[ℝ]ℝ ↦ g v) hw
  have hi := (LinearMap.flip_injective_iff₁ (B := actualKernelMomentAlgebraicDifferential Gamma normal s z)).mpr hAlgebraic
  intro a b hab
  apply hi
  rw [← actual_fundamental_flat_equals_moment_flip,← actual_fundamental_flat_equals_moment_flip,hab]

/-- Actual rank-nullity for native dnu, with its canonical dual target.
No dimension of a level manifold or subgroup is postulated. -/
theorem actual_moment_kernel_finrank_of_surjective (z : s→ℂ)
    (hSurj : Function.Surjective (actualKernelMomentDifferential Gamma normal s z)) :
    Module.finrank ℝ (actualKernelMomentDifferential Gamma normal s z).ker+
      Module.finrank ℝ (actualOriginalRealNormalMap Gamma normal s).ker=
        Module.finrank ℝ (s→ℂ) := by
  letI : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
  have hB : Function.Surjective (actualKernelMomentAlgebraicDifferential Gamma normal s z) := by
    intro f
    obtain ⟨w,hw⟩ := hSurj f.toContinuousLinearMap
    refine ⟨w,?_⟩
    ext v
    exact congrArg (fun g : (actualOriginalRealNormalMap Gamma normal s).ker→L[ℝ]ℝ ↦ g v) hw
  have h := (actualKernelMomentAlgebraicDifferential Gamma normal s z).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hB,finrank_top,Subspace.dual_finrank_eq,
    actualAlgebraicMomentDifferential_ker] at h
  exact (Nat.add_comm _ _).trans h

variable [FiniteDimensional ℝ D] {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (bounds : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))

include h0 hCompact hPrim hCharts in
theorem actual_original_zero_fundamental_injective (z : S.indices→ℂ)
    (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) :
    Function.Injective (actualKernelFundamental Gamma normal S.indices z) := by
  apply actual_fundamental_injective_of_moment_surjective
  rw [← actualKernelMoment_fderiv]
  exact actual_original_zero_level_fderiv_surjective Gamma normal Z0 R0 h0 bounds P S
    hCompact hPrim hCharts z hz

include h0 hCompact hPrim hCharts in
/-- True characteristic rank at an ORIGINAL literal zero-level point,
derived from original actual regularity rather than assumed freeness. -/
theorem actual_original_zero_characteristic_finrank (z : S.indices→ℂ)
    (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) :
    Module.finrank ℝ (actualKernelLevelCharacteristic Gamma normal S.indices z)=
      Module.finrank ℝ (actualOriginalRealNormalMap Gamma normal S.indices).ker := by
  rw [actual_kernel_characteristic_eq_fundamental_range]
  exact LinearMap.finrank_range_of_inj
    (actual_original_zero_fundamental_injective Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz)

end CannasHarness.Chapter29KernelLevelCharacteristic
