import CannasHarness.CodexAIGCChapter30CircleCechVerticalDifferential
import CannasHarness.CodexAIGCContact
import CannasHarness.CodexAIGCUnnumbered17HodgeOverlap

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace CannasHarness.Smooth.Ch30Chern
open Ch15ChartNaturality Ch17HodgeOverlap

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B]
  [IsManifold 𝓘(ℝ,E) ∞ B] {k : ℕ}

/-- The portion of an inverse chart lying over the actual open subset. -/
abbrev formChartDomain (U : Set B) (p : B) : Set E :=
  (chartAt E p).target ∩ (chartAt E p).symm ⁻¹' U

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ B] in
theorem formChartDomain_open {U : Set B} (hU : IsOpen U) (p : B) :
    IsOpen (formChartDomain (E := E) U p) := by
  exact ((chartAt E p).symm.continuousOn).isOpen_inter_preimage
    (chartAt E p).open_target hU

private theorem exteriorCoordinate_overlap (A : Form E B k) {U : Set B}
    (hU : IsOpen U) (hA : A.IsSmoothOn U)
    (p q : B) (y : E) (hy : y ∈ (chartTransition (E := E) p q).source)
    (hyU : (chartAt E p).symm y ∈ U) :
    let t := chartTransition (E := E) p q
    extDeriv (Form.inChart A p) y =
      (extDeriv (Form.inChart A q) (t y)).compContinuousLinearMap (fderiv ℝ t y) := by
  dsimp only
  let t := chartTransition (E := E) p q
  have hsrc : (chartAt E p).symm y ∈ (chartAt E q).source :=
    ((chartTransition_source (E := E) p q) ▸ hy).2
  have hty : t y ∈ formChartDomain (E := E) U q := by
    refine ⟨chartTransition_mapsTo p q hy, ?_⟩
    change (chartAt E q).symm (chartAt E q ((chartAt E p).symm y)) ∈ U
    rw [(chartAt E q).left_inv hsrc]
    exact hyU
  have hf : DifferentiableAt ℝ (Form.inChart A q) (t y) :=
    ((hA q _ hty).contDiffAt ((formChartDomain_open hU q).mem_nhds hty)).differentiableAt (by simp)
  have hev : Form.inChart A p =ᶠ[𝓝 y]
      (fun z => (Form.inChart A q (t z)).compContinuousLinearMap (fderiv ℝ t z)) := by
    filter_upwards [t.open_source.mem_nhds hy] with z hz
    rw [← chartOverlapEquiv_deriv p q z hz]
    exact realForm_inChart_overlap A p q z hz
  have ht : ContDiffAt ℝ 2 t y := (chartTransition_contDiffAt p q y hy).of_le (by
    exact WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top))
  rw [hev.extDeriv_eq, extDeriv_pullback hf ht (by simp)]

/-- The actual fixed-chart identity for exterior derivatives on open subdomains. -/
theorem exteriorDerivative_inChart_onOpen (A : Form E B k) {U : Set B}
    (hU : IsOpen U) (hA : A.IsSmoothOn U) (p : B) :
    EqOn (Form.inChart A.exteriorDerivative p)
      (extDerivWithin (Form.inChart A p) (formChartDomain (E := E) U p))
      (formChartDomain (E := E) U p) := by
  intro y hy
  let q := (chartAt E p).symm y
  have hyt : y ∈ (chartTransition (E := E) p q).source := by
    rw [chartTransition_source]
    exact ⟨hy.1, mem_chart_source E q⟩
  have hh := exteriorCoordinate_overlap A hU hA p q y hyt hy.2
  dsimp only at hh
  have hq : chartAt E q q ∈ (chartAt E q).target :=
    (chartAt E q).map_source (mem_chart_source E q)
  have hwithin {S : Set E} {z : E} (hS : S ∈ 𝓝 z) (a : E → (E [⋀^Fin k]→L[ℝ] ℝ)) :
      extDerivWithin a S z = extDeriv a z := by
    simp [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds hS]
  rw [hwithin ((formChartDomain_open hU p).mem_nhds hy), hh,
    chartTransition_fderiv p q y hyt]
  change _ = (extDeriv (Form.inChart A q) (chartAt E q q)).compContinuousLinearMap _
  rw [← hwithin ((chartAt E q).open_target.mem_nhds hq)]
  rfl

/-- Native exterior derivative preserves smoothness on any open subset. -/
theorem exteriorDerivative_smoothOn (A : Form E B k) {U : Set B}
    (hU : IsOpen U) (hA : A.IsSmoothOn U) : A.exteriorDerivative.IsSmoothOn U := by
  intro p
  let S := formChartDomain (E := E) U p
  let L : (E →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)) →L[ℝ] (E [⋀^Fin (k+1)]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ
  have hD : ContDiffOn ℝ ∞ (extDerivWithin (Form.inChart A p) S) S :=
    L.contDiff.comp_contDiffOn
      ((hA p).fderivWithin (formChartDomain_open hU p).uniqueDiffOn
        (by rw [ENat.coe_top_add_one]))
  exact hD.congr (exteriorDerivative_inChart_onOpen A hU hA p)

/-- The genuine locally smooth de Rham differential squares to zero. -/
theorem exteriorDerivative_sq_onOpen (A : Form E B k) {U : Set B}
    (hU : IsOpen U) (hA : A.IsSmoothOn U) (x : B) (hx : x ∈ U) :
    A.exteriorDerivative.exteriorDerivative x = 0 := by
  let e := chartAt E x
  let S := formChartDomain (E := E) U x
  have hs : IsOpen S := formChartDomain_open hU x
  have he : x ∈ e.source := mem_chart_source E x
  have hxS : e x ∈ S :=
    ⟨e.map_source he, by change e.symm (e x) ∈ U; rwa [e.left_inv he]⟩
  have heq := exteriorDerivative_inChart_onOpen A hU hA x
  have hd : extDerivWithin (extDerivWithin (Form.inChart A x) S) S (e x) = 0 :=
    extDerivWithin_extDerivWithin_apply (hA x _ hxS)
      (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top))
      hs.uniqueDiffOn (subset_closure (hs.interior_eq.symm ▸ hxS)) hxS
  have hext : extDerivWithin (Form.inChart A.exteriorDerivative x) e.target (e x) =
      extDerivWithin (Form.inChart A.exteriorDerivative x) S (e x) := by
    simp only [extDerivWithin, fderivWithin_of_mem_nhds (hs.mem_nhds hxS),
      fderivWithin_of_mem_nhds (e.open_target.mem_nhds (e.map_source he))]
  change (extDerivWithin (Form.inChart A.exteriorDerivative x) e.target (e x)).compContinuousLinearMap _ = 0
  rw [hext, extDerivWithin_congr' heq hxS, hd]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

#print axioms exteriorDerivative_inChart_onOpen
#print axioms exteriorDerivative_smoothOn
#print axioms exteriorDerivative_sq_onOpen
end CannasHarness.Smooth.Ch30Chern
