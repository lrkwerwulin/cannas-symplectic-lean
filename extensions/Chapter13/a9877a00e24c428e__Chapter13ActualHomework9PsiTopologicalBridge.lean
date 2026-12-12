import CannasHarness.Chapter13ActualHomework9PsiMatrixIdentity
import CannasHarness.Chapter13ActualHomework9FrameTopology
import CannasHarness.Chapter13ActualHomework9PositiveMetrics

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section

open Set Function Module Topology
namespace CannasHarness.Smooth.HW09ActualPsi

universe u w
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type w} [Fintype ι] [DecidableEq ι]
variable (Ω : LinearMap.BilinForm ℝ V) (L₀ : Submodule ℝ V) (h₀ : BookLagrangian Ω L₀)
variable (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) (b : Basis ι ℝ R.1)

abbrev bookCompatibleOperatorTopology : TopologicalSpace (BookCompatibleStructures Ω) :=
  TopologicalSpace.induced (fun J : BookCompatibleStructures Ω =>
    bookOperatorMatrix Ω L₀ h₀ R hR b J.1) inferInstance

def bookMetricCoordinate (G : BookPositiveMetrics L₀) : Matrix ι ι ℝ :=
  let b₀ := bookDualLagrangianBasis Ω L₀ h₀ R hR b
  LinearMap.toMatrix b₀ b₀.dualBasis G.1

def bookPsiMatrixPairEquiv (alt : Ω.IsAlt) (hN : Ω.Nondegenerate) :
    BookCompatibleStructures Ω ≃ (BookSymmetricMatrices ι×BookPositiveMetrics L₀) :=
  (bookHomework9PsiEquiv Ω alt L₀ h₀).trans
    ((bookLagrangianGraphMatrixEquiv Ω alt hN L₀ h₀ R hR b).prodCongr (Equiv.refl _))

theorem bookPsiMatrixPair_inverse_representation (alt : Ω.IsAlt) (hN : Ω.Nondegenerate)
    (p : BookSymmetricMatrices ι×BookPositiveMetrics L₀) :
    let s := -p.1.1
    let c := -bookMetricCoordinate Ω L₀ h₀ R hR b p.2
    bookOperatorMatrix Ω L₀ h₀ R hR b ((bookPsiMatrixPairEquiv Ω L₀ h₀ R hR b alt hN).symm p).1 =
      Matrix.fromBlocks (s*c) (-c⁻¹-s*c*s) c (-c*s) := by
  let L := bookLagrangianGraphEquiv Ω alt hN L₀ h₀ R hR
  let P := bookSymmetricGraphSlopes_matrixEquiv Ω alt L₀ h₀ R hR b
  let S := P.symm p.1
  let b₀ := bookDualLagrangianBasis Ω L₀ h₀ R hR b
  let C := bookReferenceMetricBridge Ω L₀ h₀ R hR p.2
  have hS : LinearMap.toMatrix b b₀ S.1 = -p.1.1 := by
    rw [bookActualSlope_plain_matrix Ω L₀ h₀ R hR b alt]
    change -(P (P.symm p.1)).1= -p.1.1
    rw [P.apply_symm_apply]
  have hC : LinearMap.toMatrix b₀ b C.toLinearMap =
      -bookMetricCoordinate Ω L₀ h₀ R hR b p.2 :=
    bookActualMetricBridge_plain_matrix Ω L₀ h₀ R hR b alt p.2
  have he := bookReconstructedOperator_matrix Ω L₀ h₀ R hR b alt hN S p.2
  dsimp only at he
  change bookOperatorMatrix Ω L₀ h₀ R hR b (bookHomework9PsiInverse Ω alt L₀ h₀ (L S) p.2).1 = _
  rw [he,hS,hC]

theorem bookPsiMetricBlock_det_ne_zero (alt : Ω.IsAlt) (G : BookPositiveMetrics L₀) :
    (-bookMetricCoordinate Ω L₀ h₀ R hR b G).det ≠ 0 := by
  let C := bookReferenceMetricBridge Ω L₀ h₀ R hR G
  let b₀ := bookDualLagrangianBasis Ω L₀ h₀ R hR b
  have h := bookLinearEquiv_matrix_det_ne_zero b₀ b C
  rw [bookActualMetricBridge_plain_matrix Ω L₀ h₀ R hR b alt] at h
  exact h

theorem bookPsiMatrixPair_forward_extraction (alt : Ω.IsAlt) (hN : Ω.Nondegenerate)
    (J : BookCompatibleStructures Ω) :
    let p := bookPsiMatrixPairEquiv Ω L₀ h₀ R hR b alt hN J
    let M := bookOperatorMatrix Ω L₀ h₀ R hR b J.1
    let A : Matrix ι ι ℝ := M.submatrix Sum.inl Sum.inl
    let C : Matrix ι ι ℝ := M.submatrix Sum.inr Sum.inl
    C.det ≠ 0 ∧ p.1.1 = -(A*C⁻¹) ∧ bookMetricCoordinate Ω L₀ h₀ R hR b p.2= -C := by
  let e := bookPsiMatrixPairEquiv Ω L₀ h₀ R hR b alt hN
  let p := e J
  let M := bookOperatorMatrix Ω L₀ h₀ R hR b J.1
  let A : Matrix ι ι ℝ := M.submatrix Sum.inl Sum.inl
  let C : Matrix ι ι ℝ := M.submatrix Sum.inr Sum.inl
  let s := -p.1.1
  let c := -bookMetricCoordinate Ω L₀ h₀ R hR b p.2
  have h := bookPsiMatrixPair_inverse_representation Ω L₀ h₀ R hR b alt hN p
  change bookOperatorMatrix Ω L₀ h₀ R hR b (e.symm (e J)).1 =
    Matrix.fromBlocks (s*c) (-c⁻¹-s*c*s) c (-c*s) at h
  rw [e.symm_apply_apply] at h
  have hC : C=c := by
    ext i j
    exact congrArg (fun Q : Matrix (ι⊕ι) (ι⊕ι) ℝ => Q (Sum.inr i) (Sum.inl j)) h
  have hA : A=s*c := by
    ext i j
    exact congrArg (fun Q : Matrix (ι⊕ι) (ι⊕ι) ℝ => Q (Sum.inl i) (Sum.inl j)) h
  have hd : c.det ≠ 0 := bookPsiMetricBlock_det_ne_zero Ω L₀ h₀ R hR b alt p.2
  change C.det ≠ 0 ∧ p.1.1 = -(A*C⁻¹) ∧ bookMetricCoordinate Ω L₀ h₀ R hR b p.2= -C
  refine ⟨hC.symm ▸ hd,?_,?_⟩
  · rw [hA,hC,mul_assoc,Matrix.mul_nonsing_inv c (isUnit_iff_ne_zero.mpr hd),mul_one]
    change p.1.1= -(-p.1.1)
    rw [neg_neg]
  · rw [hC]
    change _= -(-bookMetricCoordinate Ω L₀ h₀ R hR b p.2)
    rw [neg_neg]

theorem bookContinuous_matrix_inv_nonzero {X : Type*} [TopologicalSpace X]
    {F : X→Matrix ι ι ℝ} (hF : Continuous F) (hdet : ∀ p, (F p).det≠0) :
    Continuous (fun p => (F p)⁻¹) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have h : ContinuousAt (Ring.inverse : ℝ→ℝ) (F p).det := by
    simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ (hdet p))
  exact (continuousAt_matrix_inv _ h).comp (x := p) hF.continuousAt

/-- The original Ψ, with its already verified symmetric graph coordinate,
is a homeomorphism for the actual operator and positive-metric matrix topologies. -/
def bookPsiMatrixPairHomeo (alt : Ω.IsAlt) (hN : Ω.Nondegenerate) :
    letI : TopologicalSpace (BookCompatibleStructures Ω) := bookCompatibleOperatorTopology Ω L₀ h₀ R hR b
    letI : TopologicalSpace (BookSymmetricMatrices ι) := bookSymmetricMatrixTopology
    letI : TopologicalSpace (BookPositiveMetrics L₀) :=
      bookMetricMatrixTopology (bookDualLagrangianBasis Ω L₀ h₀ R hR b)
    BookCompatibleStructures Ω ≃ₜ (BookSymmetricMatrices ι×BookPositiveMetrics L₀) := by
  letI : TopologicalSpace (BookCompatibleStructures Ω) := bookCompatibleOperatorTopology Ω L₀ h₀ R hR b
  letI : TopologicalSpace (BookSymmetricMatrices ι) := bookSymmetricMatrixTopology
  letI : TopologicalSpace (BookPositiveMetrics L₀) :=
    bookMetricMatrixTopology (bookDualLagrangianBasis Ω L₀ h₀ R hR b)
  let e := bookPsiMatrixPairEquiv Ω L₀ h₀ R hR b alt hN
  let F : BookCompatibleStructures Ω→Matrix (ι⊕ι) (ι⊕ι) ℝ :=
    fun J => bookOperatorMatrix Ω L₀ h₀ R hR b J.1
  let A : BookCompatibleStructures Ω→Matrix ι ι ℝ := fun J => (F J).submatrix Sum.inl Sum.inl
  let C : BookCompatibleStructures Ω→Matrix ι ι ℝ := fun J => (F J).submatrix Sum.inr Sum.inl
  let G := bookMetricCoordinate Ω L₀ h₀ R hR b
  have hF : Continuous F := continuous_induced_dom
  have hA : Continuous A := hF.matrix_submatrix Sum.inl Sum.inl
  have hC : Continuous C := hF.matrix_submatrix Sum.inr Sum.inl
  have hx (J : BookCompatibleStructures Ω) :
      (C J).det ≠ 0 ∧ (e J).1.1= -(A J*(C J)⁻¹) ∧ G (e J).2= -(C J) :=
    bookPsiMatrixPair_forward_extraction Ω L₀ h₀ R hR b alt hN J
  have hCinv := bookContinuous_matrix_inv_nonzero hC (fun J => (hx J).1)
  have hSforward : Continuous (fun J => (e J).1) := by
    apply continuous_induced_rng.mpr
    exact ((hA.matrix_mul hCinv).neg).congr (fun J => (hx J).2.1.symm)
  have hGforward : Continuous (fun J => (e J).2) := by
    apply continuous_induced_rng.mpr
    exact hC.neg.congr (fun J => (hx J).2.2.symm)
  have hG : Continuous G := continuous_induced_dom
  have hSM : Continuous (fun p : BookSymmetricMatrices ι×BookPositiveMetrics L₀ => -p.1.1) :=
    (continuous_subtype_val.comp continuous_fst).neg
  have hCM : Continuous (fun p : BookSymmetricMatrices ι×BookPositiveMetrics L₀ => -G p.2) :=
    (hG.comp continuous_snd).neg
  have hCMInv := bookContinuous_matrix_inv_nonzero hCM
    (fun p => bookPsiMetricBlock_det_ne_zero Ω L₀ h₀ R hR b alt p.2)
  have hM11 := hSM.matrix_mul hCM
  have hM12 := hCMInv.neg.sub (hM11.matrix_mul hSM)
  have hM22 := hCM.neg.matrix_mul hSM
  refine ⟨e,hSforward.prodMk hGforward,?_⟩
  apply continuous_induced_rng.mpr
  exact (hM11.matrix_fromBlocks hM12 hCM hM22).congr
    (fun p => (bookPsiMatrixPair_inverse_representation Ω L₀ h₀ R hR b alt hN p).symm)

#print axioms bookPsiMatrixPair_inverse_representation
#print axioms bookPsiMatrixPair_forward_extraction
#print axioms bookPsiMatrixPairHomeo
end CannasHarness.Smooth.HW09ActualPsi
