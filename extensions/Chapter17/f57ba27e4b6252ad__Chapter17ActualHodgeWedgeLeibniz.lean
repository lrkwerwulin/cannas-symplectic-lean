import CannasHarness.Chapter17ActualExteriorGramLeibniz
import CannasHarness.Chapter17ActualVariableMetricCodifferential

/-! The true local signed product rule and the same-metric pointwise
boundary identity behind the printed Hodge adjoint exercise.
There is no integral statement. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2600000

noncomputable section
open scoped BigOperators ContDiff
open ContinuousAlternatingMap
namespace CannasHarness.Ch17HodgeStar

variable {d k l : ℕ}

theorem frameExterior_fun_finset_sum_at {ι : Type*} (S : Finset ι) (a : ι → CoordField d k)
    (x : CoordSpace d) (hd : ∀ i ∈ S, DifferentiableAt ℝ (a i) x) :
    frameExterior (fun y => ∑ i ∈ S, a i y) x = ∑ i ∈ S, frameExterior (a i) x := by
  change alternatizeUncurryFin (fderiv ℝ (fun y => ∑ i ∈ S, a i y) x) = _
  rw [fderiv_fun_sum hd]
  exact map_sum (alternatizeUncurryFinCLM (n:=k) ℝ (CoordSpace d) ℝ)
    (fun i => fderiv ℝ (a i) x) S

/-- The literal real degree d-1 product has the genuine graded
Leibniz derivative at every differentiability point. -/
theorem frameExterior_actualExteriorWedge_top_leibniz_at
    (a : CoordField (k+l+1) k) (b : CoordField (k+l+1) l) (x : CoordSpace (k+l+1))
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    frameExterior (fun y => actualExteriorWedge (a y) (b y)) x =
      actualTopWedge (Nat.add_right_comm k 1 l) (frameExterior a x) (b x) +
      (-1 : ℝ)^k • actualTopWedge (rfl : k+(l+1)=k+l+1) (a x) (frameExterior b x) := by
  let f := fun (s : CoordSubset (k+l+1) k) y => a y (orderedCoordFrame s)
  let g := fun (t : CoordSubset (k+l+1) l) y => b y (orderedCoordFrame t)
  let A := fun s y => f s y • coordinateWedge s
  let B := fun t y => g t y • coordinateWedge t
  have hf (s : CoordSubset (k+l+1) k) : DifferentiableAt ℝ (f s) x :=
    (ContinuousAlternatingMap.apply ℝ (CoordSpace (k+l+1)) ℝ
      (orderedCoordFrame s)).differentiableAt.comp x ha
  have hg (t : CoordSubset (k+l+1) l) : DifferentiableAt ℝ (g t) x :=
    (ContinuousAlternatingMap.apply ℝ (CoordSpace (k+l+1)) ℝ
      (orderedCoordFrame t)).differentiableAt.comp x hb
  have ea : a = fun y => ∑ s, A s y :=
    funext fun y => (coordinateWedge_basis_expansion (a y)).symm
  have eb : b = fun y => ∑ t, B t y :=
    funext fun y => (coordinateWedge_basis_expansion (b y)).symm
  have eda : frameExterior a x = ∑ s, frameExterior (A s) x := by
    rw [ea]
    exact frameExterior_fun_finset_sum_at Finset.univ A x (fun s _ => (hf s).smul_const _)
  have edb : frameExterior b x = ∑ t, frameExterior (B t) x := by
    rw [eb]
    exact frameExterior_fun_finset_sum_at Finset.univ B x (fun t _ => (hg t).smul_const _)
  let W := fun s t y => actualExteriorWedge (A s y) (B t y)
  have hw : (fun y => actualExteriorWedge (a y) (b y)) = fun y => ∑ s, ∑ t, W s t y := by
    funext y
    rw [congrFun ea y,congrFun eb y,actualExteriorWedge_sum_left]
    apply Finset.sum_congr rfl
    intro s _
    rw [actualExteriorWedge_sum_right]
  have hW (s : CoordSubset (k+l+1) k) (t : CoordSubset (k+l+1) l) :
      DifferentiableAt ℝ (W s t) x := by
    have he : W s t = fun y => (f s y * g t y) •
        metricGramWedge (Fin.append (orderedCoordFrame s) (orderedCoordFrame t)) := by
      funext y
      change actualExteriorWedge (f s y • coordinateWedge s) (g t y • coordinateWedge t) = _
      rw [← metricGramWedge_ordered_frame s,← metricGramWedge_ordered_frame t,
        actualExteriorWedge_smul_left,actualExteriorWedge_smul_right,actualExteriorWedge_on_gram,smul_smul]
    rw [he]
    exact ((hf s).mul (hg t)).smul_const _
  have ew (s : CoordSubset (k+l+1) k) :
      frameExterior (fun y => ∑ t, W s t y) x = ∑ t, frameExterior (W s t) x :=
    frameExterior_fun_finset_sum_at Finset.univ (W s) x (fun t _ => hW s t)
  rw [hw,frameExterior_fun_finset_sum_at Finset.univ (fun s y => ∑ t, W s t y) x
    (fun s _ => DifferentiableAt.fun_sum (fun t _ => hW s t)),eda,edb,congrFun ea x,congrFun eb x]
  simp_rw [ew]
  simp only [actualTopWedge_sum_left,actualTopWedge_sum_right,Finset.smul_sum]
  have hswap :
      (∑ s, ∑ t, frameExterior (W s t) x) = ∑ t, ∑ s, frameExterior (W s t) x := Finset.sum_comm
  rw [hswap,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have hst := frameExterior_actualWedge_gram_product (f s) (g t) x (hf s) (hg t)
    (orderedCoordFrame s) (orderedCoordFrame t)
  simp only [metricGramWedge_ordered_frame] at hst
  exact hst

/-- Actual open chart version: the second factor is the original
varying metric star, differentiated as a varying field. -/
theorem frameExterior_actualHodgeWedge_leibniz_on_open
    {U : Set (CoordSpace (k+l+1))} (hU : IsOpen U)
    (G : CoordSpace (k+l+1) → RealMetricMatrix (k+l+1))
    (hG : ∀ i j : Fin (k+l+1), ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (a : CoordField (k+l+1) k) (b : CoordField (k+l+1) (k+1))
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    Set.EqOn
      (frameExterior (fun y => actualExteriorWedge (a y)
        (metricFieldStar G (Nat.add_right_comm k 1 l) b y)))
      (fun x =>
        actualTopWedge (Nat.add_right_comm k 1 l) (frameExterior a x)
          (metricFieldStar G (Nat.add_right_comm k 1 l) b x) +
        (-1 : ℝ)^k • actualTopWedge (rfl : k+(l+1)=k+l+1) (a x)
          (frameExterior (metricFieldStar G (Nat.add_right_comm k 1 l) b) x)) U := by
  intro x hx
  exact frameExterior_actualExteriorWedge_top_leibniz_at a
    (metricFieldStar G (Nat.add_right_comm k 1 l) b) x
    ((ha.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx))
    (((metricFieldStar_contDiffOn G (Nat.add_right_comm k 1 l) hG hp hb).differentiableOn
      (by simp) x hx).differentiableAt (hU.mem_nhds hx))

theorem printedCodiffSign_square_product_is_boundary_sign (h : (k+1)+l=d) :
    printedCodiffSign d (k+1) * (-1 : ℝ)^(k*(l+1)) = -((-1 : ℝ)^k) := by
  subst d
  rw [printedCodiffSign,← pow_add]
  have he : ((k+1+l)*(k+1+1)+1) + k*(l+1) =
      (k+1) + (k*(k+1)+2*(k+k*l+l+1)) := by ring
  rw [he,pow_add,((Nat.even_mul_succ_self k).add (even_two_mul (k+k*l+l+1))).neg_one_pow,mul_one,pow_succ]
  ring

/-- Literal same metric boundary density. This does not integrate
a form, prove Stokes, or assert an integrated adjoint. -/
theorem actualHodgeAdjoint_boundary_density_on_open
    {U : Set (CoordSpace (k+l+1))} (hU : IsOpen U)
    (G : CoordSpace (k+l+1) → RealMetricMatrix (k+l+1))
    (hG : ∀ i j : Fin (k+l+1), ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (a : CoordField (k+l+1) k) (b : CoordField (k+l+1) (k+1))
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    Set.EqOn
      (frameExterior (fun y => actualExteriorWedge (a y)
        (metricFieldStar G (Nat.add_right_comm k 1 l) b y)))
      (fun x =>
        (coordinateMetricPointwisePairing (G x) (frameExterior a x) (b x) -
          coordinateMetricPointwisePairing (G x) (a x)
            (metricCodifferential G (Nat.add_right_comm k 1 l) b x)) • actualCoordinateMetricVolume (G x)) U := by
  intro x hx
  let h : (k+1)+l=k+l+1 := Nat.add_right_comm k 1 l
  have ht := frameExterior_actualHodgeWedge_leibniz_on_open hU G hG hp a b ha hb hx
  have hs := metricFieldStar_codiff_on_edge G hp h b hx
  rw [printedCodiffSign_square_product_is_boundary_sign h] at hs
  let T := fun z : CoordAlt (k+l+1) (l+1) =>
    actualTopWedge (rfl : k+(l+1)=k+l+1) (a x) z
  let E := frameExterior (metricFieldStar G h b) x
  let C := metricFieldStar G (lowerEdgeDegree h) (metricCodifferential G h b) x
  let c : ℝ := (-1 : ℝ)^k
  have hsE : C = (-c) • E := hs
  have hT : T ((-c) • E) = (-c) • T E :=
    actualTopWedge_smul_right (rfl : k+(l+1)=k+l+1) (-c) (a x) E
  have ht' : c • T E = -(T C) := calc
    _ = -(-(c • T E)) := (neg_neg _).symm
    _ = -((-c) • T E) := congrArg Neg.neg (neg_smul c (T E)).symm
    _ = -(T ((-c) • E)) := congrArg Neg.neg hT.symm
    _ = _ := congrArg (fun q => -(T q)) hsE.symm
  let L := actualTopWedge h (frameExterior a x) (metricFieldStar G h b x)
  let P := coordinateMetricPointwisePairing (G x) (frameExterior a x) (b x)
  let Q := coordinateMetricPointwisePairing (G x) (a x) (metricCodifferential G h b x)
  let vol := actualCoordinateMetricVolume (G x)
  have hL : L = P • vol := actualTopWedge_metricStar_is_pairing_volume h (G x) (frameExterior a x) (b x)
  have hR : T C = Q • vol := actualTopWedge_metricStar_is_pairing_volume
    (rfl : k+(l+1)=k+l+1) (G x) (a x) (metricCodifferential G h b x)
  change frameExterior (fun y => actualExteriorWedge (a y) (metricFieldStar G h b y)) x = (P-Q) • vol
  calc
    _ = L + c • T E := ht
    _ = L + -(T C) := congrArg (L + ·) ht'
    _ = P • vol + -(Q • vol) := congrArg₂ (· + ·) hL (congrArg Neg.neg hR)
    _ = _ := by
      rw [← sub_eq_add_neg]
      exact (sub_smul P Q vol).symm

#print axioms frameExterior_fun_finset_sum_at
#print axioms frameExterior_actualExteriorWedge_top_leibniz_at
#print axioms frameExterior_actualHodgeWedge_leibniz_on_open
#print axioms printedCodiffSign_square_product_is_boundary_sign
#print axioms actualHodgeAdjoint_boundary_density_on_open
end CannasHarness.Ch17HodgeStar
