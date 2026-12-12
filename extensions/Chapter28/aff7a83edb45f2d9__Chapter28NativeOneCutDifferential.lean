import CannasHarness.Chapter28OneCutHeightHomeomorph
import CannasHarness.Chapter28SurfaceMomentComparison

/-! Native smooth forward AND inverse and native original two-form
pullback for the ACTUAL one-cut partial homeomorphism. Smoothness at the
cut follows from a whole genuine agreement collar, not just equality of
values or a supplied inverse derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeOneCutDifferential
open CannasHarness.Smooth
open CannasHarness.Chapter28OneCutHeightHomeomorph
local notation "MI" => 𝓘(ℝ,ℂ)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [TopologicalSpace N] [ChartedSpace ℂ N]
variable {H : M → ℝ} {K : N → ℝ} (hH : Continuous H) (hK : Continuous K)
  (C D : HeightBandHomeomorph H K) (c : ℝ) (V : Set ℝ) (hVo : IsOpen V)
  (hc : c ∈ V) (hV : V ⊆ C.domain ∩ D.domain) (he : EqOn C.map D.map (H ⁻¹' V))

omit [ChartedSpace ℂ M] [ChartedSpace ℂ N] in
include hVo in
/-- The actual cut map has an actual ORIGINAL smooth-piece germ, at
every original source point including the cut level. -/
theorem oneCut_forward_germ {x : M} (hx : x ∈ (oneCut hH hK C D c V hc hV he).map.source) :
    (x ∈ C.map.source ∧ ((oneCut hH hK C D c V hc hV he).map : M → N) =ᶠ[nhds x] C.map) ∨
      (x ∈ D.map.source ∧ ((oneCut hH hK C D c V hc hV he).map : M → N) =ᶠ[nhds x] D.map) := by
  have hxH : H x ∈ cutDomain C.domain D.domain c := by
    have hh := hx
    rw [(oneCut hH hK C D c V hc hV he).source_band] at hh
    exact hh
  have hg := piecewise_height_local_germ H hH C.domain D.domain c V hVo hc hV C.map D.map he x hxH
  rcases hg with h|h
  · refine Or.inl ⟨C.source_band.symm ▸ h.1,?_⟩
    change (fun y ↦ if H y ≤ c then C.map y else D.map y) =ᶠ[nhds x] C.map
    exact h.2
  · refine Or.inr ⟨D.source_band.symm ▸ h.1,?_⟩
    change (fun y ↦ if H y ≤ c then C.map y else D.map y) =ᶠ[nhds x] D.map
    exact h.2

omit [ChartedSpace ℂ M] [ChartedSpace ℂ N] in
include hVo in
/-- The ACTUAL piecewise inverse has actual inverse-piece germs on the
whole target, including its cut. No inverse smoothness is assumed. -/
theorem oneCut_inverse_germ {y : N} (hy : y ∈ (oneCut hH hK C D c V hc hV he).map.target) :
    (y ∈ C.map.target ∧ ((oneCut hH hK C D c V hc hV he).map.symm : N → M) =ᶠ[nhds y] C.map.symm) ∨
      (y ∈ D.map.target ∧ ((oneCut hH hK C D c V hc hV he).map.symm : N → M) =ᶠ[nhds y] D.map.symm) := by
  have hyK : K y ∈ cutDomain C.domain D.domain c := by
    have hh := hy
    rw [(oneCut hH hK C D c V hc hV he).target_band] at hh
    exact hh
  have hg := piecewise_height_local_germ K hK C.domain D.domain c V hVo hc hV
    C.map.symm D.map.symm (inverse_agreement C D V hV he) y hyK
  rcases hg with h|h
  · refine Or.inl ⟨C.target_band.symm ▸ h.1,?_⟩
    change (fun z ↦ if K z ≤ c then C.map.symm z else D.map.symm z) =ᶠ[nhds y] C.map.symm
    exact h.2
  · refine Or.inr ⟨D.target_band.symm ▸ h.1,?_⟩
    change (fun z ↦ if K z ≤ c then C.map.symm z else D.map.symm z) =ᶠ[nhds y] D.map.symm
    exact h.2

include hVo in
/-- Native C∞ forward smoothness across the actual height cut. -/
theorem oneCut_contMDiffOn
    (hC : ContMDiffOn MI MI ∞ C.map C.map.source) (hD : ContMDiffOn MI MI ∞ D.map D.map.source) :
    ContMDiffOn MI MI ∞ (oneCut hH hK C D c V hc hV he).map (oneCut hH hK C D c V hc hV he).map.source := by
  intro x hx
  rcases oneCut_forward_germ hH hK C D c V hVo hc hV he hx with ⟨hxC,hg⟩|⟨hxD,hg⟩
  · exact (((hC x hxC).contMDiffAt (C.map.open_source.mem_nhds hxC)).congr_of_eventuallyEq hg).contMDiffWithinAt
  · exact (((hD x hxD).contMDiffAt (D.map.open_source.mem_nhds hxD)).congr_of_eventuallyEq hg).contMDiffWithinAt

include hVo in
/-- Native C∞ smoothness of the actual inverse across its target cut. -/
theorem oneCut_inverse_contMDiffOn
    (hC : ContMDiffOn MI MI ∞ C.map.symm C.map.target) (hD : ContMDiffOn MI MI ∞ D.map.symm D.map.target) :
    ContMDiffOn MI MI ∞ (oneCut hH hK C D c V hc hV he).map.symm (oneCut hH hK C D c V hc hV he).map.target := by
  intro y hy
  rcases oneCut_inverse_germ hH hK C D c V hVo hc hV he hy with ⟨hyC,hg⟩|⟨hyD,hg⟩
  · exact (((hC y hyC).contMDiffAt (C.map.open_target.mem_nhds hyC)).congr_of_eventuallyEq hg).contMDiffWithinAt
  · exact (((hD y hyD).contMDiffAt (D.map.open_target.mem_nhds hyD)).congr_of_eventuallyEq hg).contMDiffWithinAt

variable [IsManifold MI ∞ M] [IsManifold MI ∞ N]

omit [IsManifold MI ∞ M] in
/-- Genuine native tensor pullback is unchanged by actual equality on
a whole original neighborhood, by exact value and native derivative. -/
theorem native_form_pullback_eq_of_germ (θ : SymplecticForm ℂ N) {f g : M → N} {x : M}
    (hg : f =ᶠ[nhds x] g) : Form.pullback (E := ℂ) f θ.form x = Form.pullback (E := ℂ) g θ.form x := by
  have hp := hg.eq_of_nhds
  have hd := hg.mfderiv_eq (I := MI) (I' := MI)
  change (θ.form (f x)).compContinuousLinearMap (mfderiv MI MI f x) =
    (θ.form (g x)).compContinuousLinearMap (mfderiv MI MI g x)
  rw [hp,hd]

include hVo in
/-- Native original symplectic pullback at EVERY cut-source point. The
actual derivative at the seam is proved via neighborhood germs. -/
theorem oneCut_form_pullback (η : SymplecticForm ℂ M) (θ : SymplecticForm ℂ N)
    (hC : ∀ x ∈ C.map.source, Form.pullback C.map θ.form x = η.form x)
    (hD : ∀ x ∈ D.map.source, Form.pullback D.map θ.form x = η.form x) :
    ∀ x ∈ (oneCut hH hK C D c V hc hV he).map.source,
      Form.pullback (oneCut hH hK C D c V hc hV he).map θ.form x = η.form x := by
  intro x hx
  rcases oneCut_forward_germ hH hK C D c V hVo hc hV he hx with ⟨hxC,hg⟩|⟨hxD,hg⟩
  · exact (native_form_pullback_eq_of_germ θ hg).trans (hC x hxC)
  · exact (native_form_pullback_eq_of_germ θ hg).trans (hD x hxD)

end CannasHarness.Chapter28NativeOneCutDifferential
