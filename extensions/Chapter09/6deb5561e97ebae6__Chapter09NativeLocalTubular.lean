import CannasHarness.Chapter09ImmersionChartData
import CannasHarness.Chapter09LocalTransverseCoordinates
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NativeLocalTubular
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
open Ch09ImmersionChartData

omit [FiniteDimensional ℝ E] in
def chartDiffeomorph (p : M) :
    PartialDiffeomorph IE IE M E ∞ where
  toPartialEquiv := (chartAt E p).toPartialEquiv
  open_source := (chartAt E p).open_source
  open_target := (chartAt E p).open_target
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
def productChart (C : Submodule ℝ E) (p : N) :
    PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) 𝓘(ℝ,F×C) (N×C) (F×C) ∞ where
  toPartialEquiv := ((chartAt F p).prod (OpenPartialHomeomorph.refl C)).toPartialEquiv
  open_source := (chartAt F p).open_source.prod isOpen_univ
  open_target := (chartAt F p).open_target.prod isOpen_univ
  contMDiffOn_toFun := by
    exact ((contMDiffOn_chart (I := IF) (x := p)).comp contMDiff_fst.contMDiffOn
      (fun _ hz=>hz.1)).prodMk_space contMDiff_snd.contMDiffOn
  contMDiffOn_invFun := by
    exact ((contMDiffOn_chart_symm (I := IF) (x := p)).comp
      contDiff_fst.contMDiff.contMDiffOn (fun _ hz=>hz.1)).prodMk
        contDiff_snd.contMDiff.contMDiffOn

/-- The genuinely native local transverse-normal neighborhood.
The original inclusion, both smooth inverse maps, actual open image,
and agreement with the zero section are proved from immersion data.
No tubular neighborhood, local inverse or normal splitting is supplied.
This is pointwise local, NOT the whole-X tubular-neighborhood theorem. -/
theorem exists_local_tubular_coordinates (S : ClosedSubmanifold F N E M) (p : N) :
    ∃ C : Submodule ℝ E,
      IsCompl (show Submodule ℝ E from
        (mfderiv IF IE S.inclusion p).toLinearMap.range) C ∧
      ∃ e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞,
        (p,0)∈e.source ∧ (∀ q : N,(q,0)∈e.source→e (q,0)=S.inclusion q) ∧
          ∀ z∈e.source,
            e z=(chartAt E (S.inclusion p)).symm
              ((chartAt E (S.inclusion p)) (S.inclusion z.1)+(z.2:E)) := by
  obtain ⟨C,hC,e,he,hes,heq⟩ :=
    Ch09LocalTransverseCoordinates.exists_transverse_partialDiffeomorph
      (domain_open S p) (coordinate S p) (coordinate_smooth S p)
      ((chartAt F p) p) (center_mem_domain S p) (coordinate_derivative_injective S p)
  have hC' : IsCompl (show Submodule ℝ E from
      (mfderiv IF IE S.inclusion p).toLinearMap.range) C := by
    rwa [(coordinate_hasFDerivAt S p).fderiv] at hC
  let j := productChart (F := F) C p
  let l := (chartDiffeomorph (E := E) (S.inclusion p)).symm
  let o := j.trans (e.trans l)
  have hj (z : N×C) : j z=((chartAt F p) z.1,z.2) := by
    rfl
  have hje : j (p,(0:C))∈e.source := by simpa [hj] using he
  have he0 : e (j (p,(0:C)))=(chartAt E (S.inclusion p)) (S.inclusion p) := by
    rw [heq,hj]
    simp only [coordinate,Function.comp_apply,
      (chartAt F p).left_inv (mem_chart_source F p),ZeroMemClass.coe_zero,add_zero]
  have hop : (p,(0:C))∈o.source := by
    change (p,(0:C))∈j.source ∧ j (p,0)∈(e.trans l).source
    refine ⟨⟨mem_chart_source F p,mem_univ _⟩,hje,?_⟩
    change e (j (p,0))∈(chartAt E (S.inclusion p)).target
    rw [he0]
    exact mem_chart_target E (S.inclusion p)
  have hjmem {z : N×C} (hz : z∈o.source) : z.1∈(chartAt F p).source := by
    have hzj : z∈j.source := hz.1
    exact hzj.1
  have hdom {z : N×C} (hz : z∈o.source) :
      ((chartAt F p) z.1)∈domain S p := by
    have hzj : j z∈e.source := hz.2.1
    simpa only [hj] using hes (j z) hzj
  have hinc {z : N×C} (hz : z∈o.source) :
      S.inclusion z.1∈(chartAt E (S.inclusion p)).source := by
    have hd := (hdom hz).2
    change S.inclusion ((chartAt F p).symm ((chartAt F p) z.1))∈(chartAt E (S.inclusion p)).source at hd
    rwa [(chartAt F p).left_inv (hjmem hz)] at hd
  have hformula {z : N×C} (hz : z∈o.source) :
      o z=(chartAt E (S.inclusion p)).symm
        ((chartAt E (S.inclusion p)) (S.inclusion z.1)+(z.2:E)) := by
    change (chartAt E (S.inclusion p)).symm (e (j z))=_
    rw [heq,hj]
    simp only [coordinate,Function.comp_apply,(chartAt F p).left_inv (hjmem hz)]
  refine ⟨C,hC',o,hop,?_,fun _ hz=>hformula hz⟩
  intro q hq
  rw [hformula hq,ZeroMemClass.coe_zero,add_zero]
  exact (chartAt E (S.inclusion p)).left_inv (hinc hq)

#print axioms exists_local_tubular_coordinates
end CannasHarness.Smooth.Ch09NativeLocalTubular
