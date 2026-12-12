import CannasHarness.Chapter30ActualPhaseSkewDetFactor
import CannasHarness.Chapter30ActualCoareaSplitSliceCharts
import CannasHarness.Chapter30ActualSymplecticMatrixDetPositive

/-! Place the true clock directions in the continuous dual basis
of the true phase-frame directions. The phase/clock row is
exactly the derivative of left trivialization of the phase
chart. All other phase entries vanish by the original signed
moment equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Topology Filter Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualTopWedge Ch30LiteralLiouville

section Frame
variable {I J D K : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Fintype I] [DecidableEq I]
local notation "TD" => (D→L[ℝ]ℝ)

def actualCoareaContinuousDualBasis (b : Basis I ℝ D) : Basis I ℝ TD :=
  b.dualBasis.map LinearMap.toContinuousLinearMap

theorem actual_coarea_dual_basis_apply (b : Basis I ℝ D) (i : I) (u : D) :
    actualCoareaContinuousDualBasis b i u = b.repr u i :=
  b.dualBasis_apply i u

def actualCoareaDomainBasis (b : Basis I ℝ D) (d : Basis J ℝ K) :
    Basis (ActualCoareaSlot I J) ℝ (D×(TD×K)) :=
  (b.prod ((actualCoareaContinuousDualBasis b).prod d)).reindex
    (Equiv.sumCongr (Equiv.refl I) (Equiv.sumComm I J))

theorem actual_coarea_basis_phase (b : Basis I ℝ D) (d : Basis J ℝ K) (i : I) :
    actualCoareaDomainBasis b d (.inl i) = (b i,0) := by
  simp [actualCoareaDomainBasis]

theorem actual_coarea_basis_reduced (b : Basis I ℝ D) (d : Basis J ℝ K) (j : J) :
    actualCoareaDomainBasis b d (.inr (.inl j)) = (0,(0,d j)) := by
  simp [actualCoareaDomainBasis]

theorem actual_coarea_basis_moment (b : Basis I ℝ D) (d : Basis J ℝ K) (i : I) :
    actualCoareaDomainBasis b d (.inr (.inr i)) = (0,(actualCoareaContinuousDualBasis b i,0)) := by
  simp [actualCoareaDomainBasis]
end Frame

section Chart
variable {G D K B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "IT" => 𝓘(ℝ,TD×K)

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  (a : PartialDiffeomorph 𝓘(ℝ,B) 𝓘(ℝ,(D→L[ℝ]ℝ)×K) X ((D→L[ℝ]ℝ)×K) ∞)
  (g : G) (y : (D→L[ℝ]ℝ)×K) (hy : y∈a.target) (T : D≃L[ℝ]D)

def actualCoareaProductJet : (D×(TD×K))≃L[ℝ]ES :=
  (T.prodCongr (actualCoareaSplitInverseJet a y hy)).trans
    ((W.ambient_localDiff (g,a.symm y)).mfderivToContinuousLinearEquiv (by simp))

variable {I J : Type*} [Fintype I] [DecidableEq I]
  (b : Basis I ℝ D) (d : Basis J ℝ K) (w : SymplecticForm (RealCoordinates (2*n)) M)

def actualCoareaAmbientSkew :
    Matrix (ActualCoareaSlot I J) (ActualCoareaSlot I J) ℝ :=
  let L := actualCoareaProductJet W a g y hy T
  let v := actualCoareaDomainBasis b d
  fun i j => Form.eval₂ w.form (W.ambient (g,a.symm y)) (L (v i)) (L (v j))

theorem actual_coarea_ambient_skew_transpose :
    (actualCoareaAmbientSkew W a g y hy T b d w).transpose =
      -(actualCoareaAmbientSkew W a g y hy T b d w) := by
  ext i j
  exact actual_alternating_two_slots_swap (E:=ES)
    (w.form (W.ambient (g,a.symm y)))
    (actualCoareaProductJet W a g y hy T (actualCoareaDomainBasis b d i))
    (actualCoareaProductJet W a g y hy T (actualCoareaDomainBasis b d j))

variable (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G => t.1*t.2))

omit [FiniteDimensional ℝ D] in
include hμ hFirst in
theorem actual_coarea_original_product_contraction (u : D) (v : D×(TD×K)) :
    let L := actualCoareaProductJet W a g y hy T
    Form.eval₂ w.form (W.ambient (g,a.symm y)) (L (u,0)) (L v) =
      v.2.1 ((actualCoareaLeftPhaseJet hmul g).symm (T u)) := by
  let C := actualCoareaLeftPhaseJet hmul g
  let F : (D×B)→L[ℝ]ES := mfderiv IP IS W.ambient (g,a.symm y)
  let J := actualCoareaSplitInverseJet a y hy
  let L := actualCoareaProductJet W a g y hy T
  have hZero : L (u,0) = F (C (C.symm (T u)),0) := by
    change F (T u,J 0) = F (C (C.symm (T u)),0)
    rw [map_zero,C.apply_symm_apply]
  have hFull : L v = F (T v.1,J v.2) := rfl
  have hC := actual_original_phase_left_contraction W μ hμ hmul g (a.symm y)
    (C.symm (T u)) (T v.1,J v.2)
  have hQ : (mfderiv IB Iμ (W.moment μ) (a.symm y) : B→L[ℝ]TD) (J v.2) = v.2.1 :=
    actual_coarea_split_inverse_moment_jet a (W.moment μ) hFirst (hμ.smooth.comp W.slice_smooth) y hy v.2
  change Form.eval₂ w.form (W.ambient (g,a.symm y)) (L (u,0)) (L v) =
    v.2.1 (C.symm (T u))
  exact (congrArg₂ (fun k l : ES => Form.eval₂ w.form (W.ambient (g,a.symm y)) k l)
    hZero hFull).trans (hC.trans (congrArg (fun α : TD => α (C.symm (T u))) hQ))

include hμ hFirst hmul in
theorem actual_coarea_original_phase_phase_zero (i j : I) :
    actualCoareaAmbientSkew W a g y hy T b d w (.inl i) (.inl j) = 0 := by
  unfold actualCoareaAmbientSkew
  rw [actual_coarea_basis_phase,actual_coarea_basis_phase]
  exact actual_coarea_original_product_contraction W a g y hy T w μ hμ hFirst hmul (b i) (b j,0)

include hμ hFirst hmul in
theorem actual_coarea_original_phase_reduced_zero (i : I) (j : J) :
    actualCoareaAmbientSkew W a g y hy T b d w (.inl i) (.inr (.inl j)) = 0 := by
  unfold actualCoareaAmbientSkew
  rw [actual_coarea_basis_phase,actual_coarea_basis_reduced]
  exact actual_coarea_original_product_contraction W a g y hy T w μ hμ hFirst hmul (b i) (0,(0,d j))

include hμ hFirst in
theorem actual_coarea_original_phase_moment_block :
    actualPhaseMomentBlock (actualCoareaAmbientSkew W a g y hy T b d w) =
      (LinearMap.toMatrix b b (T.trans (actualCoareaLeftPhaseJet hmul g).symm).toLinearEquiv.toLinearMap).transpose := by
  ext i j
  unfold actualPhaseMomentBlock actualCoareaAmbientSkew
  rw [actual_coarea_basis_phase,actual_coarea_basis_moment,Matrix.transpose_apply,LinearMap.toMatrix_apply]
  exact (actual_coarea_original_product_contraction W a g y hy T w μ hμ hFirst hmul (b i)
    (0,(actualCoareaContinuousDualBasis b j,0))).trans (actual_coarea_dual_basis_apply b j _)

include hμ hFirst in
theorem actual_coarea_original_phase_moment_det :
    (actualPhaseMomentBlock (actualCoareaAmbientSkew W a g y hy T b d w)).det =
      LinearMap.det (T.trans (actualCoareaLeftPhaseJet hmul g).symm).toLinearEquiv.toLinearMap := by
  rw [actual_coarea_original_phase_moment_block W a g y hy T b d w μ hμ hFirst hmul,
    Matrix.det_transpose,LinearMap.det_toMatrix]

theorem actual_coarea_original_ambient_det_pos [Fintype J] [DecidableEq J] :
    0 < (actualCoareaAmbientSkew W a g y hy T b d w).det := by
  let f := (actualCoareaDomainBasis b d).map (actualCoareaProductJet W a g y hy T).toLinearEquiv
  exact actual_nondegenerate_alternating_two_form_coordinate_det_pos f (w.form (W.ambient (g,a.symm y)))
    (fun u h => w.isSymplectic.2.2 _ u h)
end Chart

#print axioms actual_coarea_dual_basis_apply
#print axioms actual_coarea_original_product_contraction
#print axioms actual_coarea_original_phase_moment_det
#print axioms actual_coarea_original_ambient_det_pos
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
