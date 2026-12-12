import CannasHarness.Chapter13ActualHomework9PsiTopologicalBridge
import CannasHarness.Chapter13ActualHomework9GraphContraction

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section

open Set Function Module Topology
namespace CannasHarness.Smooth.HW09ActualPsi

universe u w
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type w} [Fintype ι] [DecidableEq ι]
variable (Ω : LinearMap.BilinForm ℝ V) (L₀ : Submodule ℝ V) (h₀ : BookLagrangian Ω L₀)
variable (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) (b : Basis ι ℝ R.1)

/-- The prescribed Ψ in the actual Grassmannian range-quotient topology, not
merely a homeomorphism to an abstractly transported matrix space. -/
def bookActualPsiGrassmannHomeo (alt : Ω.IsAlt) (hN : Ω.Nondegenerate) :
    letI : TopologicalSpace (BookCompatibleStructures Ω) := bookCompatibleOperatorTopology Ω L₀ h₀ R hR b
    letI : TopologicalSpace (BookGrassmannLagrangians Ω) := bookGrassmannFrameTopology Ω L₀ h₀ R hR b
    letI : TopologicalSpace (BookPositiveMetrics L₀) :=
      bookMetricMatrixTopology (bookDualLagrangianBasis Ω L₀ h₀ R hR b)
    BookCompatibleStructures Ω ≃ₜ (BookGrassmannChart Ω L₀×BookPositiveMetrics L₀) := by
  letI : TopologicalSpace (BookCompatibleStructures Ω) := bookCompatibleOperatorTopology Ω L₀ h₀ R hR b
  letI : TopologicalSpace (BookGrassmannLagrangians Ω) := bookGrassmannFrameTopology Ω L₀ h₀ R hR b
  letI : TopologicalSpace (BookPositiveMetrics L₀) :=
    bookMetricMatrixTopology (bookDualLagrangianBasis Ω L₀ h₀ R hR b)
  letI : TopologicalSpace (BookSymmetricMatrices ι) := bookSymmetricMatrixTopology
  exact (bookPsiMatrixPairHomeo Ω L₀ h₀ R hR b alt hN).trans
    ((bookGraphChartHomeo Ω L₀ h₀ R hR b alt hN).symm.prodCongr (Homeomorph.refl _))

theorem bookActualPsiGrassmannHomeo_literal (alt : Ω.IsAlt) (hN : Ω.Nondegenerate)
    (J : BookCompatibleStructures Ω) :
    let p := bookActualPsiGrassmannHomeo Ω L₀ h₀ R hR b alt hN J
    p.1.1.1=Submodule.map J.1 L₀ ∧ ∀ a x : L₀, p.2.1 a x=Ω a (J.1 x) := by
  let f := bookHomework9PsiEquiv Ω alt L₀ h₀
  let g := bookLagrangianGraphMatrixEquiv Ω alt hN L₀ h₀ R hR b
  let q := bookChartTransverseEquiv Ω L₀
  constructor
  · change (q.symm (g.symm (g ((f J).1)))).1.1=Submodule.map J.1 L₀
    rw [g.symm_apply_apply]
    rfl
  · intro a x
    rfl

/-- Strong contraction through the book's actual Ψ: scale the symmetric
graph matrix and interpolate the genuine restricted inner product. -/
theorem bookCompatibleStructures_strongContraction_viaPsi
    (alt : Ω.IsAlt) (hN : Ω.Nondegenerate) :
    letI : TopologicalSpace (BookCompatibleStructures Ω) := bookCompatibleOperatorTopology Ω L₀ h₀ R hR b
    ∃ c : BookCompatibleStructures Ω,
      ∃ H : BookInterval × BookCompatibleStructures Ω → BookCompatibleStructures Ω,
        Continuous H ∧ (∀ J, H (bookZeroTime,J)=J) ∧
        (∀ J, H (bookOneTime,J)=c) ∧ ∀ t, H (t,c)=c := by
  letI : TopologicalSpace (BookCompatibleStructures Ω) := bookCompatibleOperatorTopology Ω L₀ h₀ R hR b
  letI : TopologicalSpace (BookSymmetricMatrices ι) := bookSymmetricMatrixTopology
  let b₀ := bookDualLagrangianBasis Ω L₀ h₀ R hR b
  letI : TopologicalSpace (BookPositiveMetrics L₀) := bookMetricMatrixTopology b₀
  let e := bookPsiMatrixPairHomeo Ω L₀ h₀ R hR b alt hN
  obtain ⟨G₀,G,hG,hG₀,hG₁,hGc⟩ := bookPositiveMetrics_strongContraction b₀
  let q₀ : BookSymmetricMatrices ι × BookPositiveMetrics L₀ := (bookZeroSymmetricMatrix,G₀)
  let c := e.symm q₀
  let H : BookInterval × BookCompatibleStructures Ω → BookCompatibleStructures Ω :=
    fun p=>e.symm (bookSymmetricContraction (p.1,(e p.2).1),G (p.1,(e p.2).2))
  refine ⟨c,H,?_,?_,?_,?_⟩
  · have h₁ : Continuous (fun p : BookInterval×BookCompatibleStructures Ω =>
        bookSymmetricContraction (p.1,(e p.2).1)) :=
      bookSymmetricContraction_continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp (e.continuous.comp continuous_snd)))
    have h₂ : Continuous (fun p : BookInterval×BookCompatibleStructures Ω => G (p.1,(e p.2).2)) :=
      hG.comp (continuous_fst.prodMk (continuous_snd.comp (e.continuous.comp continuous_snd)))
    exact e.symm.continuous.comp (h₁.prodMk h₂)
  · intro J
    change e.symm (bookSymmetricContraction (bookZeroTime,(e J).1),G (bookMetricZeroTime,(e J).2))=J
    rw [bookSymmetricContraction_zero,hG₀]
    exact e.symm_apply_apply J
  · intro J
    change e.symm (bookSymmetricContraction (bookOneTime,(e J).1),G (bookMetricOneTime,(e J).2))=c
    rw [bookSymmetricContraction_one,hG₁]
  · intro t
    change e.symm (bookSymmetricContraction (t,(e (e.symm q₀)).1),
      G (t,(e (e.symm q₀)).2))=c
    rw [e.apply_symm_apply]
    change e.symm (bookSymmetricContraction (t,bookZeroSymmetricMatrix),G (t,G₀))=c
    rw [bookSymmetricContraction_fixed,hGc]

#print axioms bookActualPsiGrassmannHomeo
#print axioms bookActualPsiGrassmannHomeo_literal
#print axioms bookCompatibleStructures_strongContraction_viaPsi
end CannasHarness.Smooth.HW09ActualPsi
