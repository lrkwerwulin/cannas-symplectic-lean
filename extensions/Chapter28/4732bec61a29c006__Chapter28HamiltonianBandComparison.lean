import CannasHarness.Chapter28NativeOneCutDifferential
import CannasHarness.Chapter28SymplecticComparisonBandCorrection

/-! Actual full-moment Hamiltonian comparison bands and native one-cut
smooth symplectic gluing. The piecewise inverse is the ACTUAL inverse of
the constructed partial homeomorphism. No global equivalence is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28HamiltonianBandComparison
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OriginalMomentFiniteOrbits
open CannasHarness.Chapter28OneCutHeightHomeomorph
open CannasHarness.Chapter28NativeOneCutDifferential
open CannasHarness.Chapter28SymplecticComparisonBandCorrection
local notation "MI" => 𝓘(ℝ,ℂ)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold MI ∞ N]

/-- Container for actual native full-moment comparisons on full open
bands. It does not assert existence; constructions supply its fields. -/
structure HamiltonianBandComparison
    (ψ : SmoothAction CircleModel Circle ℂ M) (χ : SmoothAction CircleModel Circle ℂ N)
    (η : SymplecticForm ℂ M) (θ : SymplecticForm ℂ N)
    (μ : M → CircleModel →L[ℝ] ℝ) (ν : N → CircleModel →L[ℝ] ℝ)
    extends HeightBandHomeomorph (fun x ↦ μ x generatorModel) (fun y ↦ ν y generatorModel) where
  smooth : ContMDiffOn MI MI ∞ map map.source
  inverse_smooth : ContMDiffOn MI MI ∞ map.symm map.target
  equivariant : ∀ (u : Circle) (x : M), x ∈ map.source → map (ψ.action u x) = χ.action u (map x)
  full_moment : ∀ x ∈ map.source, ν (map x) = μ x
  form : ∀ x ∈ map.source, Form.pullback map θ.form x = η.form x

variable {ψ : SmoothAction CircleModel Circle ℂ M} {χ : SmoothAction CircleModel Circle ℂ N}
  {η : SymplecticForm ℂ M} {θ : SymplecticForm ℂ N}
  {μ : M → CircleModel →L[ℝ] ℝ} {ν : N → CircleModel →L[ℝ] ℝ}

/-- Source saturation follows from the TRUE full native moment and full
band identity, and is not an extra premise of the comparison package. -/
theorem source_saturated (C : HamiltonianBandComparison ψ χ η θ μ ν) (hm : IsMomentMap ψ η μ)
    (u : Circle) {x : M} (hx : x ∈ C.map.source) : ψ.action u x ∈ C.map.source := by
  rw [C.source_band] at hx ⊢
  change μ (ψ.action u x) generatorModel ∈ C.domain
  rw [originalCircle_moment_invariant ψ η μ hm u x]
  exact hx

theorem target_saturated (C : HamiltonianBandComparison ψ χ η θ μ ν) (hn : IsMomentMap χ θ ν)
    (u : Circle) {y : N} (hy : y ∈ C.map.target) : χ.action u y ∈ C.map.target := by
  rw [C.target_band] at hy ⊢
  change ν (χ.action u y) generatorModel ∈ C.domain
  rw [originalCircle_moment_invariant χ θ ν hn u y]
  exact hy

/-- NATIVE actual smooth Hamiltonian symplectic one-cut comparison. The
actual forward/inverse smoothness and the full form identity at the cut
are all derived from the actual collar agreement. -/
def nativeOneCut (hm : IsMomentMap ψ η μ) (hn : IsMomentMap χ θ ν)
    (C D : HamiltonianBandComparison ψ χ η θ μ ν) (c : ℝ) (V : Set ℝ)
    (hVo : IsOpen V) (hc : c ∈ V) (hV : V ⊆ C.domain ∩ D.domain)
    (he : EqOn C.map D.map ((fun x ↦ μ x generatorModel) ⁻¹' V)) :
    HamiltonianBandComparison ψ χ η θ μ ν := by
  classical
  let H := fun x ↦ μ x generatorModel
  let K := fun y ↦ ν y generatorModel
  have hH : Continuous H := (scalar_moment_contMDiff ψ η μ hm).continuous
  have hK : Continuous K := (scalar_moment_contMDiff χ θ ν hn).continuous
  let E := oneCut hH hK C.toHeightBandHomeomorph D.toHeightBandHomeomorph c V hc hV he
  refine ⟨E,oneCut_contMDiffOn hH hK _ _ c V hVo hc hV he C.smooth D.smooth,
    oneCut_inverse_contMDiffOn hH hK _ _ c V hVo hc hV he C.inverse_smooth D.inverse_smooth,?_,?_,
    oneCut_form_pullback hH hK _ _ c V hVo hc hV he η θ C.form D.form⟩
  · intro u x hx
    have hxH : H x ∈ cutDomain C.domain D.domain c := by
      have hh := hx
      rw [E.source_band] at hh
      exact hh
    have hInv : H (ψ.action u x) = H x :=
      congrArg (fun ξ : CircleModel →L[ℝ] ℝ ↦ ξ generatorModel) (originalCircle_moment_invariant ψ η μ hm u x)
    change (if H (ψ.action u x) ≤ c then C.map (ψ.action u x) else D.map (ψ.action u x)) =
      χ.action u (if H x ≤ c then C.map x else D.map x)
    rw [hInv]
    rcases (mem_cutDomain _ _ _ _).mp hxH with h|h
    · simp only [if_pos h.1]
      exact C.equivariant u x (C.source_band.symm ▸ h.2)
    · simp only [if_neg h.1]
      exact D.equivariant u x (D.source_band.symm ▸ h.2)
  · intro x hx
    rcases oneCut_forward_germ hH hK _ _ c V hVo hc hV he hx with ⟨hxC,hg⟩|⟨hxD,hg⟩
    · exact (congrArg ν hg.eq_of_nhds).trans (C.full_moment x hxC)
    · exact (congrArg ν hg.eq_of_nhds).trans (D.full_moment x hxD)

/-- The completed LEFT comparison is literally unchanged at and below
the cut. Thus later steps can preserve its original endpoint germ. -/
theorem nativeOneCut_left (hm : IsMomentMap ψ η μ) (hn : IsMomentMap χ θ ν)
    (C D : HamiltonianBandComparison ψ χ η θ μ ν) (c : ℝ) (V : Set ℝ)
    (hVo : IsOpen V) (hc : c ∈ V) (hV : V ⊆ C.domain ∩ D.domain)
    (he : EqOn C.map D.map ((fun x ↦ μ x generatorModel) ⁻¹' V))
    (x : M) (hx : μ x generatorModel ≤ c) :
    (nativeOneCut hm hn C D c V hVo hc hV he).map x = C.map x := by
  change (if μ x generatorModel ≤ c then C.map x else D.map x) = C.map x
  exact if_pos hx

/-- Postcompose an actual comparison with an actual full-moment
symplectic diffeomorphism. Full source AND target bands stay unchanged;
this will be applied only to the already constructed compact-band gauge.
-/
def postcompose (C : HamiltonianBandComparison ψ χ η θ μ ν)
    (G : N ≃ₘ⟮MI,MI⟯ N) (hGMom : ∀ y : N, ν (G y) = ν y)
    (hGEq : ∀ (u : Circle) (y : N), G (χ.action u y) = χ.action u (G y))
    (hGForm : Form.pullback G θ.form = θ.form) : HamiltonianBandComparison ψ χ η θ μ ν := by
  let e := C.map.transHomeomorph G.toHomeomorph
  have hInvMom (y : N) : ν (G.symm y) = ν y :=
    (hGMom (G.symm y)).symm.trans (congrArg ν (G.apply_symm_apply y))
  have hTarget : e.target = (fun y ↦ ν y generatorModel) ⁻¹' C.domain := by
    change G.symm ⁻¹' C.map.target = _
    rw [C.target_band]
    ext y
    change ν (G.symm y) generatorModel ∈ C.domain ↔ ν y generatorModel ∈ C.domain
    rw [hInvMom]
  have hFull (x : M) (hx : x ∈ e.source) : ν (e x) = μ x :=
    (hGMom (C.map x)).trans (C.full_moment x hx)
  refine ⟨⟨C.domain,C.domain_open,e,C.source_band,hTarget,?_⟩,?_,?_,?_,hFull,?_⟩
  · intro x hx
    exact congrArg (fun ξ : CircleModel →L[ℝ] ℝ ↦ ξ generatorModel) (hFull x hx)
  · exact G.contMDiff.comp_contMDiffOn C.smooth
  · exact C.inverse_smooth.comp G.symm.contMDiff.contMDiffOn (fun _ hx ↦ hx)
  · intro u x hx
    change G (C.map (ψ.action u x)) = χ.action u (G (C.map x))
    rw [C.equivariant u x hx,hGEq]
  · exact postcompose_symplectic_comparison η θ C.map C.smooth C.form G hGForm

end CannasHarness.Chapter28HamiltonianBandComparison
