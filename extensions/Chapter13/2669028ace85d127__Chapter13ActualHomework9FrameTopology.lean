import CannasHarness.Chapter13ActualHomework9GrassmannFrames
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
noncomputable section

open Set Function Module Topology
namespace CannasHarness.Smooth.HW09ActualPsi

universe u w
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type w} [Fintype ι] [DecidableEq ι]
variable (Ω : LinearMap.BilinForm ℝ V) (L₀ : Submodule ℝ V) (h₀ : BookLagrangian Ω L₀)
variable (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) (b : Basis ι ℝ R.1)

/-- The finite-dimensional Grassmannian frame topology, defined by the
actual range map on the full matrix frame space, before choosing graph coordinates. -/
abbrev bookGrassmannFrameTopology : TopologicalSpace (BookGrassmannLagrangians Ω) :=
  TopologicalSpace.coinduced (bookLagFrameRange Ω L₀ h₀ R hR b) inferInstance

abbrev BookOpenLagFrames :=
  (bookLagFrameRange Ω L₀ h₀ R hR b) ⁻¹' ({L | IsCompl L₀ L.1} : Set (BookGrassmannLagrangians Ω))

def bookRangeOpenFrames :
    BookOpenLagFrames Ω L₀ h₀ R hR b → BookGrassmannChart Ω L₀ :=
  ({L | IsCompl L₀ L.1} : Set (BookGrassmannLagrangians Ω)).restrictPreimage
    (bookLagFrameRange Ω L₀ h₀ R hR b)

theorem bookGrassmannChart_isOpen :
    @IsOpen (BookGrassmannLagrangians Ω) (bookGrassmannFrameTopology Ω L₀ h₀ R hR b)
      {L | IsCompl L₀ L.1} := by
  letI : TopologicalSpace (BookGrassmannLagrangians Ω) := bookGrassmannFrameTopology Ω L₀ h₀ R hR b
  have hq : IsCoinducing (bookLagFrameRange Ω L₀ h₀ R hR b) := ⟨rfl⟩
  apply hq.isOpen_preimage.mp
  have he : ((bookLagFrameRange Ω L₀ h₀ R hR b) ⁻¹'
      ({L | IsCompl L₀ L.1} : Set (BookGrassmannLagrangians Ω))) =
      {F | F.1.2.det ≠ 0} := by
    ext F
    change IsCompl L₀ (LinearMap.range (bookFrameMap Ω L₀ h₀ R hR b F.1.1 F.1.2)) ↔ _
    rw [bookFrameMap_isCompl_iff,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    rfl
  rw [he]
  exact isOpen_ne_fun ((continuous_snd.comp continuous_subtype_val).matrix_det) continuous_const

abbrev bookSymmetricMatrixTopology : TopologicalSpace (BookSymmetricMatrices ι) :=
  inferInstanceAs (TopologicalSpace {A : Matrix ι ι ℝ // ∀ i j, A i j=A j i})

def bookGraphChartEquiv (alt : Ω.IsAlt) (hN : Ω.Nondegenerate) :
    BookGrassmannChart Ω L₀ ≃ BookSymmetricMatrices ι :=
  (bookChartTransverseEquiv Ω L₀).trans
    (bookLagrangianGraphMatrixEquiv Ω alt hN L₀ h₀ R hR b)

theorem bookOpenFrameCoordinate (alt : Ω.IsAlt) (hN : Ω.Nondegenerate)
    (F : BookOpenLagFrames Ω L₀ h₀ R hR b) :
    (bookGraphChartEquiv Ω L₀ h₀ R hR b alt hN (bookRangeOpenFrames Ω L₀ h₀ R hR b F)).1 =
      F.1.1.1 * F.1.1.2⁻¹ := by
  let A := F.1.1.1
  let B := F.1.1.2
  let e := bookSlopeMatrix Ω L₀ h₀ R hR b
  let S := e.symm (A*B⁻¹)
  let E := bookLagrangianGraphEquiv Ω alt hN L₀ h₀ R hR
  have hb := (bookFrameMap_isCompl_iff Ω L₀ h₀ R hR b A B).mp F.2
  have hr := bookFrameMap_range_graph Ω L₀ h₀ R hR b A B hb
  have hi : BookLagrangian Ω (bookGraphSubmodule L₀ R S) := hr ▸ F.1.2
  have hs := (bookGraph_isLagrangian_iff_symmetric Ω alt hN L₀ h₀ R hR S).mp hi
  have he : E ⟨S,hs⟩ =
      bookChartTransverseEquiv Ω L₀ (bookRangeOpenFrames Ω L₀ h₀ R hR b F) :=
    Subtype.ext hr.symm
  change (bookSymmetricGraphSlopes_matrixEquiv Ω alt L₀ h₀ R hR b
    (E.symm (bookChartTransverseEquiv Ω L₀ (bookRangeOpenFrames Ω L₀ h₀ R hR b F)))).1=A*B⁻¹
  rw [←he,Equiv.symm_apply_apply]
  exact e.apply_symm_apply (A*B⁻¹)

def bookNormalizedOpenFrame (alt : Ω.IsAlt) (hN : Ω.Nondegenerate)
    (A : BookSymmetricMatrices ι) : BookOpenLagFrames Ω L₀ h₀ R hR b := by
  let e := bookSlopeMatrix Ω L₀ h₀ R hR b
  let S := e.symm A.1
  have hb : IsUnit (1 : Matrix ι ι ℝ) := isUnit_one
  have hr := bookFrameMap_range_graph Ω L₀ h₀ R hR b A.1 1 hb
  rw [inv_one,mul_one] at hr
  have hs : ∀ i j, e S i j=e S j i := by
    change ∀ i j, e (e.symm A.1) i j=e (e.symm A.1) j i
    rw [e.apply_symm_apply]
    exact A.2
  have hi := (bookSlopeMatrix_symmetric_iff Ω alt L₀ h₀ R hR b S).mp hs
  have hg := (bookGraph_isLagrangian_iff_symmetric Ω alt hN L₀ h₀ R hR S).mpr hi
  exact ⟨⟨(A.1,1),hr.symm ▸ hg⟩,
    (bookFrameMap_isCompl_iff Ω L₀ h₀ R hR b A.1 1).mpr hb⟩

/-- Genuine open subspace of the quotient frame topology, not a topology
defined by transport along the graph equivalence. -/
def bookGraphChartHomeo (alt : Ω.IsAlt) (hN : Ω.Nondegenerate) :
    @Homeomorph (BookGrassmannChart Ω L₀) (BookSymmetricMatrices ι)
      (TopologicalSpace.induced Subtype.val (bookGrassmannFrameTopology Ω L₀ h₀ R hR b))
      (bookSymmetricMatrixTopology (ι := ι)) := by
  letI : TopologicalSpace (BookGrassmannLagrangians Ω) := bookGrassmannFrameTopology Ω L₀ h₀ R hR b
  letI : TopologicalSpace (BookSymmetricMatrices ι) := bookSymmetricMatrixTopology (ι := ι)
  let q := bookRangeOpenFrames Ω L₀ h₀ R hR b
  let e := bookGraphChartEquiv Ω L₀ h₀ R hR b alt hN
  have hQ : IsCoinducing (bookLagFrameRange Ω L₀ h₀ R hR b) := ⟨rfl⟩
  have hq : IsCoinducing q :=
    hQ.restrictPreimage_of_isOpen (bookGrassmannChart_isOpen Ω L₀ h₀ R hR b)
  have hA : Continuous (fun F : BookOpenLagFrames Ω L₀ h₀ R hR b => F.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hB : Continuous (fun F : BookOpenLagFrames Ω L₀ h₀ R hR b => F.1.1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hInv : Continuous (fun F : BookOpenLagFrames Ω L₀ h₀ R hR b => F.1.1.2⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro F
    have hBunit := (bookFrameMap_isCompl_iff Ω L₀ h₀ R hR b F.1.1.1 F.1.1.2).mp F.2
    have hn := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hBunit)
    have hi : ContinuousAt (Ring.inverse : ℝ → ℝ) F.1.1.2.det := by
      simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ hn)
    exact (continuousAt_matrix_inv _ hi).comp (x := F) hB.continuousAt
  have he : Continuous (e ∘ q) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun F => (e (q F)).1)
    have h := hA.matrix_mul hInv
    exact h.congr fun F => (bookOpenFrameCoordinate Ω L₀ h₀ R hR b alt hN F).symm
  have he' : Continuous e := by
    rw [hq.eq_coinduced]
    exact continuous_coinduced_dom.mpr he
  let z := bookNormalizedOpenFrame Ω L₀ h₀ R hR b alt hN
  have hz : Continuous z := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_subtype_val : Continuous (Subtype.val : BookSymmetricMatrices ι → Matrix ι ι ℝ)).prodMk
      continuous_const
  have hij : ∀ A, e (q (z A)) = A := by
    intro A
    apply Subtype.ext
    rw [bookOpenFrameCoordinate]
    change A.1 * (1 : Matrix ι ι ℝ)⁻¹ = A.1
    rw [inv_one,mul_one]
  have hes : Continuous e.symm := by
    refine (hq.continuous.comp hz).congr ?_
    intro A
    apply e.injective
    rw [e.apply_symm_apply]
    exact hij A
  exact ⟨e,he',hes⟩

#print axioms bookGrassmannChart_isOpen
#print axioms bookGraphChartHomeo
end CannasHarness.Smooth.HW09ActualPsi
