import CannasHarness.CodexAIGCChapter30NativeAffineWedgePowerCore
import CannasHarness.Receipt_7ff2f9ce43d21e26

/-! §30.3 (author PDF physical203 / printed195, b015–017).
Compute the normalized signed shuffle coefficient and the actual skew
determinant on the interleaved symplectic reference basis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Module Equiv
open scoped Manifold ContDiff Topology BigOperators Matrix
namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch17HodgeCovector Ch17IntegratedAdjoint Ch17CoordinateWedge Ch17WedgeCombinatorics

abbrev ReferenceModel (m : ℕ) := Fin (2*m) → ℝ

def referenceBasis (m : ℕ) : Basis (Fin (2*m)) ℝ (ReferenceModel m) :=
  Pi.basisFun ℝ _

private def leading (m : ℕ) : ReferenceModel (m+1) →L[ℝ] ReferenceModel m :=
  (LinearMap.pi fun i : Fin (2*m) => LinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (2*(m+1)) => ℝ) (Fin.castAdd 2 i)).toContinuousLinearMap

private def lastPair (m : ℕ) : ReferenceModel (m+1) →L[ℝ] (ℝ × ℝ) :=
  ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin (2*(m+1)) => ℝ) (Fin.natAdd (2*m) (0:Fin 2))).prod
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (2*(m+1)) => ℝ)
      (Fin.natAdd (2*m) (1:Fin 2)))).toContinuousLinearMap

private theorem separate_indices {m : ℕ} (i : Fin (2*m)) (j : Fin 2) :
    Fin.castAdd 2 i ≠ Fin.natAdd (2*m) j := by
  intro h
  have e := congrArg Fin.val h
  simp only [Fin.val_castAdd,Fin.val_natAdd] at e
  omega

private theorem leading_head {m : ℕ} (i : Fin (2*m)) :
    leading m (referenceBasis (m+1) (Fin.castAdd 2 i)) = referenceBasis m i := by
  funext j
  change (referenceBasis (m+1) (Fin.castAdd 2 i)) (Fin.castAdd 2 j) = referenceBasis m i j
  simp [referenceBasis,Pi.basisFun_apply,Pi.single_apply,(Fin.castAdd_injective (2*m) 2).eq_iff]

private theorem leading_tail {m : ℕ} (i : Fin 2) :
    leading m (referenceBasis (m+1) (Fin.natAdd (2*m) i)) = 0 := by
  funext j
  change (referenceBasis (m+1) (Fin.natAdd (2*m) i)) (Fin.castAdd 2 j) = 0
  simp [referenceBasis,Pi.basisFun_apply,separate_indices j i]

private theorem lastPair_head {m : ℕ} (i : Fin (2*m)) :
    lastPair m (referenceBasis (m+1) (Fin.castAdd 2 i)) = 0 := by
  apply Prod.ext
  · change (referenceBasis (m+1) (Fin.castAdd 2 i)) (Fin.natAdd (2*m) (0:Fin 2)) = 0
    simp [referenceBasis,Pi.basisFun_apply,(separate_indices i 0).symm]
  · change (referenceBasis (m+1) (Fin.castAdd 2 i)) (Fin.natAdd (2*m) (1:Fin 2)) = 0
    simp [referenceBasis,Pi.basisFun_apply,(separate_indices i 1).symm]

private theorem lastPair_tail {m : ℕ} (i : Fin 2) :
    lastPair m (referenceBasis (m+1) (Fin.natAdd (2*m) i)) = ![(1,0),(0,1)] i := by
  have hn : Fin.natAdd (2*m) (0:Fin 2) ≠ Fin.natAdd (2*m) (1:Fin 2) := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  fin_cases i <;> apply Prod.ext
  · change (referenceBasis (m+1) (Fin.natAdd (2*m) (0:Fin 2))) (Fin.natAdd (2*m) (0:Fin 2)) = 1
    simp [referenceBasis,Pi.basisFun_apply]
  · change (referenceBasis (m+1) (Fin.natAdd (2*m) (0:Fin 2))) (Fin.natAdd (2*m) (1:Fin 2)) = 0
    simp [referenceBasis,Pi.basisFun_apply,hn.symm]
  · change (referenceBasis (m+1) (Fin.natAdd (2*m) (1:Fin 2))) (Fin.natAdd (2*m) (0:Fin 2)) = 0
    simp [referenceBasis,Pi.basisFun_apply,hn]
  · change (referenceBasis (m+1) (Fin.natAdd (2*m) (1:Fin 2))) (Fin.natAdd (2*m) (1:Fin 2)) = 1
    simp [referenceBasis,Pi.basisFun_apply]


private def planeArea : AlternatingFiber (ℝ × ℝ) 2 :=
  wedgeCAM (Basis.finTwoProd ℝ) (degreeOne (ContinuousLinearMap.fst ℝ ℝ ℝ))
    (degreeOne (ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem planeArea_eval (u v : ℝ × ℝ) :
    planeArea ![u,v] = u.1*v.2-v.1*u.2 := by
  have h := wedgeCAM_one_apply (Basis.finTwoProd ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (degreeOne (ContinuousLinearMap.snd ℝ ℝ ℝ)) (![u,v] : Fin 2 → ℝ × ℝ)
  have hh : (![u,v] : Fin 2 → ℝ × ℝ) ∘ finCongr (Nat.add_comm 1 1) = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  have h0 : (0 : Fin 2).removeNth (![u,v] : Fin 2 → ℝ × ℝ) = ![v] := by
    funext j
    fin_cases j
    rfl
  have h1 : (1 : Fin 2).removeNth (![u,v] : Fin 2 → ℝ × ℝ) = ![u] := by
    funext j
    fin_cases j
    rfl
  rw [hh,Fin.sum_univ_two,h0,h1] at h
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_zsmul,neg_zsmul] at h
  have hfst₀ : ContinuousLinearMap.fst ℝ ℝ ℝ ((![u,v] : Fin 2 → ℝ × ℝ) 0) = u.1 := rfl
  have hfst₁ : ContinuousLinearMap.fst ℝ ℝ ℝ ((![u,v] : Fin 2 → ℝ × ℝ) 1) = v.1 := rfl
  have hsnd (x : ℝ × ℝ) : (degreeOne (ContinuousLinearMap.snd ℝ ℝ ℝ)) ![x] = x.2 := rfl
  rw [hfst₀,hfst₁,hsnd,hsnd] at h
  exact h.trans (sub_eq_add_neg _ _).symm

/-- The actual alternating tensor for symplectic pairs in order
(e₀,f₀,e₁,f₁,…), with the outward +1 on each ordered pair. -/
def referencePairTensor : (m : ℕ) → AlternatingFiber (ReferenceModel m) 2
  | 0 => 0
  | m+1 => (referencePairTensor m).compContinuousLinearMap (leading m) +
      planeArea.compContinuousLinearMap (lastPair m)

private theorem lastCast_eq_firstTail (m : ℕ) :
    (Fin.last (2*m)).castSucc = Fin.natAdd (2*m) (0:Fin 2) := by
  apply Fin.ext
  simp

private theorem last_eq_secondTail (m : ℕ) :
    Fin.last (2*m+1) = Fin.natAdd (2*m) (1:Fin 2) := by
  apply Fin.ext
  simp

private theorem castSucc_castSucc_eq_head {m : ℕ} (i : Fin (2*m)) :
    i.castSucc.castSucc = Fin.castAdd 2 i := rfl

set_option maxHeartbeats 500000 in
/-- Actual normalized top signed-shuffle coefficient on the interleaved
reference basis is +1, proved recursively by removing the last symplectic pair. -/
theorem referencePair_normalized_top (m : ℕ) :
    nativeSignedTopCoefficient (referenceBasis m) (referencePairTensor m) = 1 := by
  induction m with
  | zero =>
    unfold nativeSignedTopCoefficient
    norm_num [fiberWedgePower]
  | succ m ih =>
    let b := referenceBasis (m+1)
    let A := (referencePairTensor m).compContinuousLinearMap (leading m)
    let B := planeArea.compContinuousLinearMap (lastPair m)
    let P := fiberWedgePower b A m
    have hA : fiberWedgePower b A (m+1) = 0 :=
      cylinder_basePower_succ_zero b (referenceBasis m) (leading m) (referencePairTensor m) m (by simp)
    have hB : wedgeCAM b B B = 0 := cylinder_twoRealFactor_sq_zero b (lastPair m) planeArea
    have hNorm := fiberWedgePower_normalized_single_mixed b A B m hA hB
    have H := DFunLike.congr_fun hNorm (b : Fin (2*(m+1)) → ReferenceModel (m+1))
    have hh : wedgeCAM b P B (b : Fin (2*(m+1)) → ReferenceModel (m+1)) =
      fiberWedgePower (referenceBasis m) (referencePairTensor m) m (referenceBasis m) := by
      let fst := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (lastPair m)
      let snd := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (lastPair m)
      have hB' : B = wedgeCAM b (degreeOne fst) (degreeOne snd) := by
        unfold B planeArea
        rw [cylinder_wedge_pullback b (Basis.finTwoProd ℝ)]
        rfl
      rw [hB',← (show wedgeCAM b (wedgeCAM b P (degreeOne fst)) (degreeOne snd) =
          wedgeCAM b P (wedgeCAM b (degreeOne fst) (degreeOne snd)) by
        apply ContinuousAlternatingMap.ext
        intro v
        exact wedgeCAM_assoc_apply b P (degreeOne fst) (degreeOne snd) v)]
      have ha : snd (b (Fin.last (2*m+1))) = 1 := by
        rw [last_eq_secondTail]
        change (lastPair m (referenceBasis (m+1) _)).2 = _
        rw [lastPair_tail]
        rfl
      have hb : fst (b (Fin.last (2*m)).castSucc) = 1 := by
        rw [lastCast_eq_firstTail]
        change (lastPair m (referenceBasis (m+1) _)).1 = _
        rw [lastPair_tail]
        rfl
      have hc (i : Fin (2*m+1)) : snd (b i.castSucc) = 0 := by
        refine Fin.lastCases ?_ ?_ i
        · rw [lastCast_eq_firstTail]
          change (lastPair m (referenceBasis (m+1) _)).2 = _
          rw [lastPair_tail]
          rfl
        · intro j
          rw [castSucc_castSucc_eq_head]
          change (lastPair m (referenceBasis (m+1) _)).2 = _
          rw [lastPair_head]
          rfl
      rw [cylinder_wedge_right_last]
      · rw [ha,mul_one]
        have hb' : ((Fin.last (2*m+1)).removeNth (b : Fin (2*(m+1)) → ReferenceModel (m+1))) =
            (fun i : Fin (2*m+1) => b i.castSucc) := by
          rw [Fin.removeNth_last]
          rfl
        rw [hb',cylinder_wedge_right_last]
        · rw [hb,mul_one]
          unfold P A
          rw [cylinder_fiberWedgePower_pullback b (referenceBasis m) (leading m) (referencePairTensor m) m]
          change fiberWedgePower (referenceBasis m) (referencePairTensor m) m
            (leading m ∘ (Fin.last (2*m)).removeNth (fun i : Fin (2*m+1) => b i.castSucc)) = _
          congr 1
          funext i
          change leading m (b ((Fin.last (2*m)).succAbove i).castSucc) = _
          rw [Fin.succAbove_last_apply,castSucc_castSucc_eq_head]
          exact leading_head i
        · intro i hi
          left
          refine Fin.lastCases ?_ ?_ i hi
          · intro H
            exact (H rfl).elim
          · intro j _
            rw [castSucc_castSucc_eq_head]
            change (lastPair m (referenceBasis (m+1) _)).1 = _
            rw [lastPair_head]
            rfl
      · intro i hi
        left
        refine Fin.lastCases ?_ ?_ i hi
        · intro H
          exact (H rfl).elim
        · intro j _
          exact hc j
    change nativeSignedTopCoefficient b (referencePairTensor (m+1)) = 1
    unfold nativeSignedTopCoefficient at ih ⊢
    change (↑(m+1).factorial : ℝ)⁻¹ * fiberWedgePower b (A+B) (m+1) b = _
    change _ = (↑m.factorial : ℝ)⁻¹ * wedgeCAM b P B b at H
    change (↑(m+1).factorial : ℝ)⁻¹ * fiberWedgePower b (A+B) (m+1) b = _ at H
    rw [H,hh]
    exact ih


private theorem referencePair_succ_eval (m : ℕ) (u v : ReferenceModel (m+1)) :
    referencePairTensor (m+1) ![u,v] =
      referencePairTensor m ![leading m u,leading m v] + planeArea ![lastPair m u,lastPair m v] := by
  change ((referencePairTensor m).compContinuousLinearMap (leading m) +
    planeArea.compContinuousLinearMap (lastPair m)) ![u,v] = _
  simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 2 <;> funext i <;> fin_cases i <;> rfl

set_option maxHeartbeats 300000 in
/-- The determinant of the actual interleaved standard tensor is one,
by its explicit rightmost 2×2 skew block. -/
theorem referencePair_skew_det (m : ℕ) :
    (nativeDensitySkew (referenceBasis m) (referencePairTensor m)).det = 1 := by
  induction m with
  | zero =>
    change Matrix.det (nativeDensitySkew (referenceBasis 0) (referencePairTensor 0) : Matrix (Fin 0) (Fin 0) ℝ) = 1
    exact Matrix.det_isEmpty
  | succ m ih =>
    let D := nativeDensitySkew (referenceBasis m) (referencePairTensor m)
    let K := nativeDensitySkew (referenceBasis (m+1)) (referencePairTensor (m+1))
    let e : Fin (2*m) ⊕ Fin 2 ≃ Fin (2*(m+1)) := finSumFinEquiv
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;-1,0]
    have hL (i : Fin (2*m)) : e (Sum.inl i) = Fin.castAdd 2 i := rfl
    have hR (j : Fin 2) : e (Sum.inr j) = Fin.natAdd (2*m) j := rfl
    have h0 (u : ReferenceModel m) : referencePairTensor m ![0,u] = 0 :=
      (referencePairTensor m).map_coord_zero 0 rfl
    have h1 (u : ReferenceModel m) : referencePairTensor m ![u,0] = 0 :=
      (referencePairTensor m).map_coord_zero 1 rfl
    have hK : K.submatrix e e = Matrix.fromBlocks D 0 0 J := by
      ext i j
      change referencePairTensor (m+1) ![referenceBasis (m+1) (e i),referenceBasis (m+1) (e j)] = _
      rw [referencePair_succ_eval]
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          rw [hL,hL,leading_head,leading_head,lastPair_head,lastPair_head,planeArea_eval]
          simp [D,nativeDensitySkew]
        | inr j =>
          rw [hL,hR,leading_tail,lastPair_head,h1,planeArea_eval]
          simp
      | inr i =>
        cases j with
        | inl j =>
          rw [hR,hL,leading_tail,lastPair_head,h0,planeArea_eval]
          simp
        | inr j =>
          rw [hR,hR,leading_tail,leading_tail,lastPair_tail,lastPair_tail,h0,zero_add]
          fin_cases i <;> fin_cases j <;> norm_num [planeArea_eval,J]
    have hJ : J.det = 1 := by
      rw [Matrix.det_fin_two]
      norm_num [J]
    change K.det = 1
    rw [← Matrix.det_submatrix_equiv_self e K,hK,Matrix.det_fromBlocks_zero₂₁,hJ,mul_one]
    exact ih

/-- Unconditional reference comparison, without a postulated
Pfaffian: both native quantities have the checked value one. -/
theorem referencePair_density_matches (m : ℕ) :
    Real.sqrt (nativeDensitySkew (referenceBasis m) (referencePairTensor m)).det =
      |nativeSignedTopCoefficient (referenceBasis m) (referencePairTensor m)| := by
  rw [referencePair_skew_det,referencePair_normalized_top,Real.sqrt_one,abs_one]


private def pairIndex {m : ℕ} (i : Fin m) (a : Fin 2) : Fin (2*m) :=
  ⟨2*i.val+a.val,by omega⟩

private theorem pairIndex_head {m : ℕ} (i : Fin m) (a : Fin 2) :
    pairIndex i.castSucc a = Fin.castAdd 2 (pairIndex i a) := rfl

private theorem pairIndex_last (m : ℕ) (a : Fin 2) :
    pairIndex (Fin.last m) a = Fin.natAdd (2*m) a := rfl

private def planeJ : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;-1,0]

private theorem planeArea_axes (a b : Fin 2) :
    planeArea ![(![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) a,
      (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) b] = planeJ a b := by
  fin_cases a <;> fin_cases b <;> norm_num [planeArea_eval,planeJ]

private theorem referencePair_axes (m : ℕ) (i j : Fin m) (a b : Fin 2) :
    referencePairTensor m ![referenceBasis m (pairIndex i a), referenceBasis m (pairIndex j b)] =
      if i = j then planeJ a b else 0 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    have h0 (u : ReferenceModel m) : referencePairTensor m ![0,u] = 0 :=
      (referencePairTensor m).map_coord_zero 0 rfl
    have h1 (u : ReferenceModel m) : referencePairTensor m ![u,0] = 0 :=
      (referencePairTensor m).map_coord_zero 1 rfl
    have hA0 (u : ℝ × ℝ) : planeArea ![0,u] = 0 := planeArea.map_coord_zero 0 rfl
    have hA1 (u : ℝ × ℝ) : planeArea ![u,0] = 0 := planeArea.map_coord_zero 1 rfl
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [referencePair_succ_eval,pairIndex_last,pairIndex_last,leading_tail,leading_tail,
          lastPair_tail,lastPair_tail,h0,zero_add,planeArea_axes,if_pos rfl]
      · rw [referencePair_succ_eval,pairIndex_last,pairIndex_head,leading_tail,leading_head,
          lastPair_tail,lastPair_head,h0,hA1,add_zero,if_neg (Fin.castSucc_ne_last j).symm]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [referencePair_succ_eval,pairIndex_head,pairIndex_last,leading_head,leading_tail,
          lastPair_head,lastPair_tail,h1,hA0,add_zero,if_neg (Fin.castSucc_ne_last i)]
      · rw [referencePair_succ_eval,pairIndex_head,pairIndex_head,leading_head,leading_head,
          lastPair_head,lastPair_head,hA0,add_zero,ih i j]
        simp only [(Fin.castSucc_injective m).eq_iff]


private def pairInterleave (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2*m) :=
  let f : Fin m ⊕ Fin m → Fin (2*m) := Sum.elim (fun i => pairIndex i 0) (fun i => pairIndex i 1)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨by
    intro x y h
    have H := congrArg Fin.val h
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        change 2*i.val+0 = 2*j.val+0 at H
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr j =>
        change 2*i.val+0 = 2*j.val+1 at H
        omega
    | inr i =>
      cases y with
      | inl j =>
        change 2*i.val+1 = 2*j.val+0 at H
        omega
      | inr j =>
        change 2*i.val+1 = 2*j.val+1 at H
        exact congrArg Sum.inr (Fin.ext (by omega)),
    by simp; omega⟩)

private theorem alt_eval_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : AlternatingFiber E 2) (u v : E) : A ![v,u] = -A ![u,v] := by
  have h := A.toAlternatingMap.map_swap (v := ![u,v]) (i := (0:Fin 2)) (j := 1) (by decide)
  have hE : ![u,v] ∘ Equiv.swap (0:Fin 2) 1 = ![v,u] := by
    funext i
    fin_cases i <;> simp
  rwa [hE] at h

set_option maxHeartbeats 400000 in
/-- Given an actual adapted symplectic basis of the original tensor, the
reference value transports to every native ordered basis by the checked
common Jacobian law. -/
theorem nativeDensity_matches_of_symplectic_basis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (c : Basis (Fin (2*m)) ℝ E) (A : AlternatingFiber E 2)
    (b : Basis (Fin m ⊕ Fin m) ℝ E)
    (hee : ∀ i j, A ![b (.inl i), b (.inl j)] = 0)
    (hff : ∀ i j, A ![b (.inr i), b (.inr j)] = 0)
    (hef : ∀ i j, A ![b (.inl i), b (.inr j)] = if i=j then 1 else 0) :
    Real.sqrt (nativeDensitySkew c A).det = |nativeSignedTopCoefficient c A| := by
  let L := (b.equiv (referenceBasis m) (pairInterleave m)).toContinuousLinearEquiv
  let R := referencePairTensor m
  have hL (i : Fin m ⊕ Fin m) : L (b i) = referenceBasis m (pairInterleave m i) :=
    b.equiv_apply _ _ _
  have hE (i j : Fin m ⊕ Fin m) : A ![b i,b j] = R ![L (b i),L (b j)] := by
    rw [hL,hL]
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change A ![b (.inl i), b (.inl j)] =
          referencePairTensor m ![referenceBasis m (pairIndex i 0),referenceBasis m (pairIndex j 0)]
        rw [hee,referencePair_axes]
        simp [planeJ]
      | inr j =>
        change A ![b (.inl i), b (.inr j)] =
          referencePairTensor m ![referenceBasis m (pairIndex i 0),referenceBasis m (pairIndex j 1)]
        rw [hef,referencePair_axes]
        rfl
    | inr i =>
      cases j with
      | inl j =>
        change A ![b (.inr i), b (.inl j)] =
          referencePairTensor m ![referenceBasis m (pairIndex i 1),referenceBasis m (pairIndex j 0)]
        rw [alt_eval_swap A (b (.inl j)) (b (.inr i)),hef,referencePair_axes]
        by_cases h : i = j <;> simp [h,eq_comm,planeJ]
      | inr j =>
        change A ![b (.inr i), b (.inr j)] =
          referencePairTensor m ![referenceBasis m (pairIndex i 1),referenceBasis m (pairIndex j 1)]
        rw [hff,referencePair_axes]
        simp [planeJ]
  have hA : A = R.compContinuousLinearMap L.toContinuousLinearMap := by
    have H : A.toAlternatingMap = (R.compContinuousLinearMap L.toContinuousLinearMap).toAlternatingMap := by
      apply b.ext_alternating
      intro v _
      have hv : (fun i : Fin 2 => b (v i)) = ![b (v 0),b (v 1)] := by
        funext i
        fin_cases i <;> rfl
      rw [hv]
      change A ![b (v 0),b (v 1)] = R (L ∘ ![b (v 0),b (v 1)])
      have h : (L : E → ReferenceModel m) ∘ ![b (v 0), b (v 1)] =
          ![L (b (v 0)),L (b (v 1))] := by
        funext i
        fin_cases i <;> rfl
      rw [h]
      exact hE _ _
    apply ContinuousAlternatingMap.ext
    intro v
    exact DFunLike.congr_fun H v
  rw [hA]
  exact nativeDensity_compare_pullback_of_reference (referenceBasis m) c R
    L.toContinuousLinearMap (referencePair_density_matches m)


section StandardResolution
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def altToBilin (A : AlternatingFiber E 2) : LinearMap.BilinForm ℝ E :=
  let l := ContinuousLinearMap.coeLM ℝ (M := E) (N₃ := ℝ)
  let C := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  l.comp (C.symm.toLinearEquiv.toLinearMap.comp A.curryLeft.toLinearMap)

omit [FiniteDimensional ℝ E] in
private theorem altToBilin_eval (A : AlternatingFiber E 2) (u v : E) :
    altToBilin A u v = A ![u,v] := by
  let C := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  have h := congrArg (fun f : AlternatingFiber E 1 => f ![v]) (C.apply_symm_apply (A.curryLeft u))
  change altToBilin A u v = A.curryLeft u ![v] at h
  exact h

/-- Nondegenerate real two-tensors: the absolute actual normalized
signed-shuffle top coefficient agrees with the skew determinant square
root. The direct standard-form proof fixes the numerical factor. -/
theorem nativeDensity_matches_nondegenerate {m : ℕ} (c : Basis (Fin (2*m)) ℝ E)
    (A : AlternatingFiber E 2)
    (hA : ∀ u : E, (∀ v : E, A ![u,v] = 0) → u = 0) :
    Real.sqrt (nativeDensitySkew c A).det = |nativeSignedTopCoefficient c A| := by
  let Ω := altToBilin A
  have hs : CannasHarness.skew Ω := by
    intro u v
    exact (altToBilin_eval A u v).trans
      ((alt_eval_swap A v u).trans (congrArg Neg.neg (altToBilin_eval A v u).symm))
  obtain ⟨k,n,b,hr,hee,hff,hef⟩ := CannasHarness.standard_form Ω hs
  have hk : k = 0 := by
    by_contra hn
    let i : Fin k := ⟨0, Nat.pos_of_ne_zero hn⟩
    apply b.ne_zero (.inl i)
    apply hA
    intro v
    exact (altToBilin_eval A (b (.inl i)) v).symm.trans (hr i v)
  subst k
  let b' := b.reindex (Equiv.emptySum (Fin 0) (Fin n ⊕ Fin n))
  have Hn : n = m := by
    have h1 := Module.finrank_eq_card_basis b'
    have h2 := Module.finrank_eq_card_basis c
    simp at h1 h2
    omega
  subst n
  have hb (j : Fin m ⊕ Fin m) : b' j = b (.inr j) := by
    rw [Module.Basis.reindex_apply]
    rfl
  refine nativeDensity_matches_of_symplectic_basis c A b' ?_ ?_ ?_
  · intro i j
    rw [hb,hb,← altToBilin_eval]
    exact hee i j
  · intro i j
    rw [hb,hb,← altToBilin_eval]
    exact hff i j
  · intro i j
    rw [hb,hb,← altToBilin_eval]
    exact hef i j

end StandardResolution

section NativeCharts
open MeasureTheory
open scoped ENNReal
variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*m)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*m)) ∞ M]
local notation "V" => RealCoordinates (2*m)
local notation "IV" => 𝓘(ℝ,V)
private def frameNative (m : ℕ) : Basis (Fin (2*m)) ℝ (RealCoordinates (2*m)) :=
  (EuclideanSpace.basisFun _ _).toBasis

theorem actualAdditionalChartDensity_eq_abs_normalized (w : SymplecticForm V M)
    (e : OpenPartialHomeomorph V M) (he : e.MDifferentiable IV IV)
    (y : V) (hy : y ∈ e.source) :
    additionalChartLiouvilleDensity w e y =
      |nativeSignedTopCoefficient (frameNative m) (Form.pullback e w.form y)| := by
  let L := he.mfderiv hy
  change Real.sqrt (nativeDensitySkew (frameNative m) (Form.pullback e w.form y)).det = _
  apply nativeDensity_matches_nondegenerate
  intro u hu
  apply L.injective
  have hzero : L u = 0 := by
    apply w.isSymplectic.2.2 (e y) (L u)
    intro v
    obtain ⟨a,rfl⟩ := L.surjective v
    have hv := hu a
    change (w.form (e y)) (L ∘ ![u,a]) = 0 at hv
    have heq : (L : V → V) ∘ ![u,a] = ![L u,L a] := by
      funext i
      fin_cases i <;> rfl
    rw [heq] at hv
    exact hv
  exact hzero.trans L.map_zero.symm

variable [MeasurableSpace M]

/-- The actual Liouville measure, on a smooth auxiliary chart overlap,
is the integral of the **absolute normalized wedge coefficient**.
No principal-fiber Fubini/gluing assertion is made here. -/
theorem liouvilleMeasure_additionalChart_abs_normalized (w : SymplecticForm V M)
    (η : LiouvilleMeasure (n := m) w) (p : M) (e : OpenPartialHomeomorph V M)
    (he : ContMDiffOn IV IV ∞ e e.source)
    (he' : ContMDiffOn IV IV ∞ e.symm e.target)
    (U : Set V) (hU : MeasurableSet U)
    (hU' : U ⊆ e.source ∩ e ⁻¹' (chartAt V p).source) :
    η.measure (e '' U) =
      ∫⁻ y in U, ENNReal.ofReal
        |nativeSignedTopCoefficient (frameNative m) (Form.pullback e w.form y)| ∂volume := by
  rw [liouvilleMeasure_additionalChart w η p e he U hU hU']
  apply setLIntegral_congr_fun hU
  intro y hy
  have h : e.MDifferentiable IV IV := ⟨he.mdifferentiableOn (by simp),he'.mdifferentiableOn (by simp)⟩
  change ENNReal.ofReal (additionalChartLiouvilleDensity w e y) = _
  rw [actualAdditionalChartDensity_eq_abs_normalized w e h y (hU' hy).1]

end NativeCharts

#print axioms referencePair_normalized_top
#print axioms referencePair_skew_det
#print axioms referencePair_density_matches
#print axioms nativeDensity_matches_of_symplectic_basis
#print axioms nativeDensity_matches_nondegenerate
#print axioms actualAdditionalChartDensity_eq_abs_normalized
#print axioms liouvilleMeasure_additionalChart_abs_normalized
end CannasHarness.Smooth.Ch30LocalDHDensity
