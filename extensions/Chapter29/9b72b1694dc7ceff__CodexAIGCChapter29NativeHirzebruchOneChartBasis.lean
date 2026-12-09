import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneTopology
import CannasHarness.CodexAIGCChapter29NativeHirzebruchGlobalSmooth

/-! The incidence charts are specified independently in the
homogeneous model: over a nonzero base pivot i, the fiber line is
[z:xᵢ], not the normalized sphere's [u₀:u₁]. This file defines the
explicit parametrizations using only incidence coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

open Set Topology
open CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology

theorem hirzTwoHom_nonzero_coordinate (x : HopfCoords 1) (hx : x ≠ 0) :
    x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra! h
  exact hx (funext fun j ↦ by
    fin_cases j
    · exact h.1
    · exact h.2)

theorem hirzOneAffineHom_zero_zero (z : HopfAffine 1) : hopfAffineHom 1 0 z 0 = 1 :=
  hopfAffineHom_pivot 1 0 z

theorem hirzOneAffineHom_zero_one (z : HopfAffine 1) : hopfAffineHom 1 0 z 1 = z 0 :=
  hopfAffineHom_succAbove 1 0 z 0

theorem hirzOneAffineHom_one_zero (z : HopfAffine 1) : hopfAffineHom 1 1 z 0 = z 0 :=
  hopfAffineHom_succAbove 1 1 z 0

theorem hirzOneAffineHom_one_one (z : HopfAffine 1) : hopfAffineHom 1 1 z 1 = 1 :=
  hopfAffineHom_pivot 1 1 z

def hirzBlowupTriple (a b : HopfCoords 1) : HopfCoords 2 :=
  ![b 1*a 0,b 1*a 1,b 0]

theorem hirzBlowupTriple_ne_zero (a b : HopfCoords 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    hirzBlowupTriple a b ≠ 0 := by
  intro h
  have e₀ : b 1*a 0 = 0 := congrFun h (0 : Fin 3)
  have e₁ : b 1*a 1 = 0 := congrFun h (1 : Fin 3)
  have e₂ : b 0 = 0 := congrFun h (2 : Fin 3)
  have H := (hirzTwoHom_nonzero_coordinate b hb).resolve_left (not_not_intro e₂)
  rcases hirzTwoHom_nonzero_coordinate a ha with h₀ | h₁
  · exact (mul_ne_zero H h₀) e₀
  · exact (mul_ne_zero H h₁) e₁

def hirzBlowupParam (i j : Fin 2) (u : HirzPivotParams) : HirzOneIncidence :=
  let a := hopfAffineHom 1 i u.1
  let b := hopfAffineHom 1 j u.2
  ⟨(Projectivization.mk ℂ (hirzBlowupTriple a b) (hirzBlowupTriple_ne_zero _ _
      (hopfAffineHom_ne_zero 1 i u.1) (hopfAffineHom_ne_zero 1 j u.2)),
    hopfFromAffine 1 i u.1),
    (hirzOneIncidence_mk_iff _ _ _ _).2 (show (b 1*a 0)*a 1 = (b 1*a 1)*a 0 by ring)⟩

def hirzBlowupAmbientPivot (i j : Fin 2) : Fin 3 :=
  if j = 0 then 2 else i.castSucc

def hirzBlowupAmbientNumerator (i j : Fin 2) : Fin 3 :=
  if j = 0 then i.castSucc else 2

def hirzBlowupDomain (i j : Fin 2) : Set HirzOneIncidence :=
  {p | p.val.2 ∈ hopfAffineDomain 1 i ∧
       p.val.1 ∈ hopfAffineDomain 2 (hirzBlowupAmbientPivot i j)}

theorem hirzBlowupDomain_isOpen (i j : Fin 2) : IsOpen (hirzBlowupDomain i j) :=
  ((hopfAffineDomain_open 1 i).preimage (continuous_snd.comp continuous_subtype_val)).inter
    ((hopfAffineDomain_open 2 _).preimage (continuous_fst.comp continuous_subtype_val))

theorem hirzBlowupTriple_castSucc (a b : HopfCoords 1) (i : Fin 2) :
    hirzBlowupTriple a b i.castSucc = b 1*a i := by fin_cases i <;> rfl

theorem hirzBlowupParam_mem (i j : Fin 2) (u : HirzPivotParams) :
    hirzBlowupParam i j u ∈ hirzBlowupDomain i j := by
  refine ⟨hopfFromAffine_mem 1 i u.1,(hopfAffineDomain_mk 2 _ ⟨_,_⟩).2 ?_⟩
  fin_cases j
  · change hopfAffineHom 1 0 u.2 0 ≠ 0
    rw [hirzOneAffineHom_zero_zero]
    exact one_ne_zero
  · change hirzBlowupTriple (hopfAffineHom 1 i u.1) (hopfAffineHom 1 1 u.2) i.castSucc ≠ 0
    rw [hirzBlowupTriple_castSucc,hirzOneAffineHom_one_one,hopfAffineHom_pivot,one_mul]
    exact one_ne_zero

/-- Actual homogeneous ratio (defined globally, only used as a chart
function when its denominator is the nonzero pivot). -/
def hirzBlowupRatio (k l : Fin 3) (p : HopfProjective 2) : ℂ :=
  Projectivization.lift (K := ℂ) (fun x : HopfRaw 2 ↦ x.val k / x.val l) (fun a b c e ↦ by
    have hc : c ≠ 0 := fun h ↦ a.property (by simpa [h] using e)
    change a.val k / a.val l = b.val k / b.val l
    rw [e]
    exact mul_div_mul_left _ _ hc) p

theorem hirzBlowupRatio_mk (k l : Fin 3) (x : HopfCoords 2) (hx : x ≠ 0) :
    hirzBlowupRatio k l (Projectivization.mk ℂ x hx) = x k / x l := rfl

def hirzBlowupRead (i j : Fin 2) (p : HirzOneIncidence) : HirzPivotParams :=
  (hopfAffineCoordinates 1 i p.val.2,
    fun _ ↦ hirzBlowupRatio (hirzBlowupAmbientNumerator i j) (hirzBlowupAmbientPivot i j) p.val.1)

theorem hirzBlowupRead_param (i j : Fin 2) (u : HirzPivotParams) :
    hirzBlowupRead i j (hirzBlowupParam i j u) = u := by
  apply Prod.ext
  · exact hopfAffineCoordinates_fromAffine 1 i u.1
  · funext k
    have hk : k = 0 := Fin.eq_zero k
    subst k
    change hirzBlowupRatio (hirzBlowupAmbientNumerator i j) (hirzBlowupAmbientPivot i j)
      (Projectivization.mk ℂ (hirzBlowupTriple
        (hopfAffineHom 1 i u.1) (hopfAffineHom 1 j u.2))
        (hirzBlowupTriple_ne_zero _ _ (hopfAffineHom_ne_zero 1 i u.1)
          (hopfAffineHom_ne_zero 1 j u.2))) = _
    rw [hirzBlowupRatio_mk]
    fin_cases j
    · change hirzBlowupTriple (hopfAffineHom 1 i u.1) (hopfAffineHom 1 0 u.2) i.castSucc / hopfAffineHom 1 0 u.2 0 = _
      rw [hirzBlowupTriple_castSucc,hopfAffineHom_pivot,hirzOneAffineHom_zero_one,
        hirzOneAffineHom_zero_zero,mul_one,div_one]
    · change hopfAffineHom 1 1 u.2 0 / hirzBlowupTriple (hopfAffineHom 1 i u.1) (hopfAffineHom 1 1 u.2) i.castSucc = _
      rw [hirzBlowupTriple_castSucc,hopfAffineHom_pivot 1 i u.1,hirzOneAffineHom_one_zero,
        hirzOneAffineHom_one_one,mul_one,div_one]

end CannasHarness.Delzant.Ch29Hirzebruch
