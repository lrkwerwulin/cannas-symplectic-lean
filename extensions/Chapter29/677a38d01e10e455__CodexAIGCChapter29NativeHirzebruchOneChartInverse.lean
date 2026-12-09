import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneChartBasis

/-! Direct inverse and open coverage for the genuine incidence
charts, using only xt=ys and the two nonzero homogeneous pivots. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open Set Topology
open CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology

theorem hirzBlowupRatio_rep (k l : Fin 3) (p : HopfProjective 2) :
    hirzBlowupRatio k l p = p.rep k / p.rep l := by
  conv_lhs => rw [← p.mk_rep]
  exact hirzBlowupRatio_mk k l _ _

theorem hirzOneIncidence_proportional (p : HirzOneIncidence) (i k : Fin 2) :
    p.val.1.rep i.castSucc * p.val.2.rep k =
      p.val.1.rep k.castSucc * p.val.2.rep i := by
  fin_cases i <;> fin_cases k
  · rfl
  · exact p.property
  · exact p.property.symm
  · rfl

theorem hirzBlowupBaseHom_rep (p : HopfProjective 1) (i : Fin 2)
    (hi : p ∈ hopfAffineDomain 1 i) :
    hopfAffineHom 1 i (hopfAffineCoordinates 1 i p) = (p.rep i)⁻¹ • p.rep := by
  have hr : hopfAffineCoordinates 1 i p = hopfAffineRatios 1 i p.rep := by
    conv_lhs => rw [← p.mk_rep]
    rfl
  have hpi : p.rep i ≠ 0 := hi
  rw [hr]
  funext j
  refine i.succAboveCases ?_ (fun k ↦ ?_) j
  · change hopfAffineHom 1 i (hopfAffineRatios 1 i p.rep) i = (p.rep i)⁻¹*p.rep i
    rw [hopfAffineHom_pivot,inv_mul_cancel₀ hpi]
  · change hopfAffineHom 1 i (hopfAffineRatios 1 i p.rep) (i.succAbove k) =
      (p.rep i)⁻¹*p.rep (i.succAbove k)
    rw [hopfAffineHom_succAbove]
    exact div_eq_inv_mul _ _

theorem hirzBlowupFiberHom_rep (p : HirzOneIncidence) (i j : Fin 2)
    (h : p ∈ hirzBlowupDomain i j) :
    hopfAffineHom 1 j (hirzBlowupRead i j p).2 =
      (p.val.1.rep (hirzBlowupAmbientPivot i j))⁻¹ •
        (![p.val.1.rep 2,p.val.1.rep i.castSucc] : HopfCoords 1) := by
  let x := p.val.1.rep
  have hp : x (hirzBlowupAmbientPivot i j) ≠ 0 := h.2
  funext k
  fin_cases j <;> fin_cases k
  · change hopfAffineHom 1 0 _ 0 = (x 2)⁻¹*x 2
    rw [hirzOneAffineHom_zero_zero,inv_mul_cancel₀ (show x 2 ≠ 0 from hp)]
  · change hopfAffineHom 1 0 _ 1 = (x 2)⁻¹*x i.castSucc
    rw [hirzOneAffineHom_zero_one]
    change hirzBlowupRatio i.castSucc 2 p.val.1 = _
    rw [hirzBlowupRatio_rep]
    exact div_eq_inv_mul _ _
  · change hopfAffineHom 1 1 _ 0 = (x i.castSucc)⁻¹*x 2
    rw [hirzOneAffineHom_one_zero]
    change hirzBlowupRatio 2 i.castSucc p.val.1 = _
    rw [hirzBlowupRatio_rep]
    exact div_eq_inv_mul _ _
  · change hopfAffineHom 1 1 _ 1 = (x i.castSucc)⁻¹*x i.castSucc
    rw [hirzOneAffineHom_one_one,inv_mul_cancel₀ (show x i.castSucc ≠ 0 from hp)]

theorem hirzBlowupParam_read (p : HirzOneIncidence) (i j : Fin 2)
    (h : p ∈ hirzBlowupDomain i j) :
    hirzBlowupParam i j (hirzBlowupRead i j p) = p := by
  let x := p.val.1.rep
  let a := p.val.2.rep
  let k := hirzBlowupAmbientPivot i j
  have hai : a i ≠ 0 := h.1
  let A := hopfAffineHom 1 i (hirzBlowupRead i j p).1
  let B := hopfAffineHom 1 j (hirzBlowupRead i j p).2
  have eA : A = (a i)⁻¹ • a := hirzBlowupBaseHom_rep p.val.2 i h.1
  have eB : B = (x k)⁻¹ • (![x 2,x i.castSucc] : HopfCoords 1) :=
    hirzBlowupFiberHom_rep p i j h
  have hraw : hirzBlowupTriple A B = (x k)⁻¹ • x := by
    have aux (l : Fin 2) : hirzBlowupTriple A B l.castSucc = (x k)⁻¹*x l.castSucc := by
      rw [hirzBlowupTriple_castSucc,eA,eB]
      change ((x k)⁻¹*x i.castSucc)*((a i)⁻¹*a l) = (x k)⁻¹*x l.castSucc
      calc
        _ = ((x k)⁻¹*(a i)⁻¹)*(x i.castSucc*a l) := by ring
        _ = ((x k)⁻¹*(a i)⁻¹)*(x l.castSucc*a i) := by
          rw [show x i.castSucc*a l = x l.castSucc*a i from hirzOneIncidence_proportional p i l]
        _ = _ := by
          have H : (a i)⁻¹*(a i) = 1 := inv_mul_cancel₀ hai
          calc
            _ = ((x k)⁻¹*x l.castSucc)*((a i)⁻¹*a i) := by ring
            _ = _ := by rw [H,mul_one]
    funext l
    fin_cases l
    · exact aux 0
    · exact aux 1
    · change B 0 = (x k)⁻¹*x 2
      exact congrFun eB (0 : Fin 2)
  apply Subtype.ext
  apply Prod.ext
  · change Projectivization.mk ℂ _ _ = p.val.1
    exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(x k)⁻¹,hraw.symm⟩).trans p.val.1.mk_rep
  · exact hopfFromAffine_affineCoordinates 1 i p.val.2 h.1

theorem hirzBlowupDomains_cover (p : HirzOneIncidence) :
    ∃ ij : Fin 2 × Fin 2, p ∈ hirzBlowupDomain ij.1 ij.2 := by
  obtain ⟨i,hi⟩ := hopfAffineDomains_cover 1 p.val.2
  let x := p.val.1.rep
  let a := p.val.2.rep
  by_cases h : x 2 = 0
  · have hxi : x i.castSucc ≠ 0 := by
      intro he
      have hai : a i ≠ 0 := hi
      have q (k : Fin 2) : x k.castSucc = 0 := by
        have hh : x i.castSucc * a k = x k.castSucc * a i :=
          hirzOneIncidence_proportional p i k
        rw [he,zero_mul] at hh
        exact (mul_eq_zero.mp hh.symm).resolve_right hai
      apply p.val.1.rep_nonzero
      funext l
      fin_cases l
      · exact q 0
      · exact q 1
      · exact h
    exact ⟨(i,1),hi,hxi⟩
  · exact ⟨(i,0),hi,h⟩

end CannasHarness.Delzant.Ch29Hirzebruch
