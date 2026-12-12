import CannasHarness.Chapter13ActualHomework9FrameTopology

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7600000
noncomputable section

open Set Function Module Topology
namespace CannasHarness.Smooth.HW09ActualPsi

abbrev BookInterval := Set.Icc (0 : ℝ) 1
def bookZeroTime : BookInterval := ⟨0,le_rfl,zero_le_one⟩
def bookOneTime : BookInterval := ⟨1,zero_le_one,le_rfl⟩

universe u w
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type w}

def bookZeroSymmetricMatrix : BookSymmetricMatrices ι := ⟨0,fun _ _ => rfl⟩

def bookSymmetricContraction (p : BookInterval × BookSymmetricMatrices ι) :
    BookSymmetricMatrices ι :=
  ⟨(1-p.1.1) • p.2.1,fun i j => by
    change (1-p.1.1) * p.2.1 i j=(1-p.1.1)*p.2.1 j i
    rw [p.2.2 i j]⟩

theorem bookSymmetricContraction_continuous :
    letI := bookSymmetricMatrixTopology (ι := ι)
    Continuous (bookSymmetricContraction (ι := ι)) := by
  letI := bookSymmetricMatrixTopology (ι := ι)
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  change Continuous (fun p : BookInterval×BookSymmetricMatrices ι =>
    (1-p.1.1) * p.2.1 i j)
  apply Continuous.mul
  · exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  · exact (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_snd))

theorem bookSymmetricContraction_zero (A : BookSymmetricMatrices ι) :
    bookSymmetricContraction (bookZeroTime,A)=A := by
  apply Subtype.ext
  change (1-(0:ℝ)) • A.1=A.1
  rw [sub_zero,one_smul]

theorem bookSymmetricContraction_one (A : BookSymmetricMatrices ι) :
    bookSymmetricContraction (bookOneTime,A)=bookZeroSymmetricMatrix := by
  apply Subtype.ext
  change (1-(1:ℝ)) • A.1=0
  rw [sub_self,zero_smul]

theorem bookSymmetricContraction_fixed (t : BookInterval) :
    bookSymmetricContraction (t, bookZeroSymmetricMatrix (ι := ι))=bookZeroSymmetricMatrix := by
  apply Subtype.ext
  change (1-t.1) • (0 : Matrix ι ι ℝ)=0
  rw [smul_zero]

variable [Fintype ι] [DecidableEq ι]

/-- Literal strong contraction of the open transverse Lagrangian locus in the
actual finite-dimensional Grassmannian frame topology. -/
theorem bookActualGrassmannChart_strongContraction
    (Ω : LinearMap.BilinForm ℝ V) (L₀ : Submodule ℝ V) (h₀ : BookLagrangian Ω L₀)
    (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) (b : Basis ι ℝ R.1)
    (alt : Ω.IsAlt) (hN : Ω.Nondegenerate) :
    letI : TopologicalSpace (BookGrassmannLagrangians Ω) := bookGrassmannFrameTopology Ω L₀ h₀ R hR b
    ∃ c : BookGrassmannChart Ω L₀, ∃ H : BookInterval × BookGrassmannChart Ω L₀ →
        BookGrassmannChart Ω L₀,
      Continuous H ∧ (∀ L, H (bookZeroTime,L)=L) ∧ (∀ L, H (bookOneTime,L)=c) ∧
      ∀ t : BookInterval, H (t,c)=c := by
  letI : TopologicalSpace (BookGrassmannLagrangians Ω) := bookGrassmannFrameTopology Ω L₀ h₀ R hR b
  letI : TopologicalSpace (BookSymmetricMatrices ι) := bookSymmetricMatrixTopology
  let e := bookGraphChartHomeo Ω L₀ h₀ R hR b alt hN
  let c := e.symm bookZeroSymmetricMatrix
  refine ⟨c, fun p => e.symm (bookSymmetricContraction (p.1,e p.2)), ?_,?_,?_,?_⟩
  · exact e.symm.continuous.comp (bookSymmetricContraction_continuous.comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  · intro L
    change e.symm (bookSymmetricContraction (bookZeroTime,e L))=L
    rw [bookSymmetricContraction_zero,e.symm_apply_apply]
  · intro L
    change e.symm (bookSymmetricContraction (bookOneTime,e L))=c
    rw [bookSymmetricContraction_one]
  · intro t
    change e.symm (bookSymmetricContraction (t,e (e.symm bookZeroSymmetricMatrix)))=c
    rw [e.apply_symm_apply,bookSymmetricContraction_fixed]

#print axioms bookSymmetricContraction_continuous
#print axioms bookActualGrassmannChart_strongContraction
end CannasHarness.Smooth.HW09ActualPsi
