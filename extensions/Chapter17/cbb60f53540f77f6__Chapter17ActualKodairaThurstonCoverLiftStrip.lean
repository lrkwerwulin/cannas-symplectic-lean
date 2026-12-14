import CannasHarness.Chapter17ActualKodairaThurstonCoverLiftUniqueness
import Mathlib.Topology.Order.OrderClosed

/-! Actually extend lifts over one closed time strip with values in one of
the original cover's true evenly covered windows. Then realize finitely
many such strips as one jointly continuous lift. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Function Topology
open scoped unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

def ktLiftTimeClamp (l u r : I) : I := min (max r l) u

theorem ktLiftTimeClamp_continuous (l u : I) : Continuous (ktLiftTimeClamp l u) :=
  (continuous_id.max continuous_const).min continuous_const

theorem ktLiftTimeClamp_mem {l u : I} (hlu : l ≤ u) (r : I) :
    ktLiftTimeClamp l u r ∈ Icc l u :=
  ⟨le_min (le_max_right _ _) hlu,min_le_right _ _⟩

theorem ktLiftTimeClamp_eq {l u r : I} (hr : r ∈ Icc l u) : ktLiftTimeClamp l u r = r := by
  rw [ktLiftTimeClamp,max_eq_left hr.1,min_eq_left hr.2]

/-- A continuous lift that is currently verified through time t.
Its extension to later clock values carries no assertion until checked. -/
def KTLiftThrough {A : Type*} [TopologicalSpace A] (p : A × I → ActualKTQuotient)
    (z₀ : A → Phase) (t : I) : Prop :=
  ∃ F : A × I → Phase, Continuous F ∧ (∀ a, F (a,0) = z₀ a) ∧
    ∀ a r, r ≤ t → ktProjection (F (a,r)) = p (a,r)

theorem ktLiftThrough_zero {A : Type*} [TopologicalSpace A] (p : A × I → ActualKTQuotient)
    (z₀ : A → Phase) (hz₀ : Continuous z₀) (h₀ : ∀ a, ktProjection (z₀ a) = p (a,0)) :
    KTLiftThrough p z₀ 0 := by
  refine ⟨fun v => z₀ v.1,hz₀.comp continuous_fst,fun _ => rfl,?_⟩
  intro a r hr
  have hr0 : r = 0 := le_antisymm hr bot_le
  subst r
  exact h₀ a

/-- Extend one actual lift across one entire closed time strip.
The sheet label along the matching edge is computed using the true
product trivialization, so the construction is jointly continuous even
when the label varies between components of the parameter space. -/
theorem ktLiftThrough_extend {A : Type*} [TopologicalSpace A] (p : A × I → ActualKTQuotient)
    (hp : Continuous p) (z₀ : A → Phase) {l u : I} (hlu : l ≤ u)
    (h : KTLiftThrough p z₀ l) (W : KTActualCoverWindow)
    (hW : ∀ a r, r ∈ Icc l u → p (a,r) ∈ W.region) : KTLiftThrough p z₀ u := by
  obtain ⟨F,hF,hF0,hFp⟩ := h
  let start (a : A) : (ktProjection ⁻¹' W.region : Set Phase) :=
    ⟨F (a,l),by
      change ktProjection (F (a,l)) ∈ W.region
      rw [hFp a l le_rfl]
      exact hW a l ⟨le_rfl,hlu⟩⟩
  let label (a : A) : PrintedGamma := (W.product (start a)).2
  let base (v : A×I) : W.region :=
    ⟨p (v.1,ktLiftTimeClamp l u v.2),hW _ _ (ktLiftTimeClamp_mem hlu _)⟩
  let G (v : A×I) : Phase := W.product.symm (base v,label v.1)
  have hstart : Continuous start := (hF.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have hlabel : Continuous label := continuous_snd.comp (W.product.continuous.comp hstart)
  have hbase : Continuous base :=
    (hp.comp (continuous_fst.prodMk ((ktLiftTimeClamp_continuous l u).comp continuous_snd))).subtype_mk _
  have hG : Continuous G := continuous_subtype_val.comp
    (W.product.symm.continuous.comp (hbase.prodMk (hlabel.comp continuous_fst)))
  have hmatch (a : A) : G (a,l) = F (a,l) := by
    have hb : base (a,l) = (W.product (start a)).1 := by
      apply Subtype.ext
      change p (a,ktLiftTimeClamp l u l) = (W.product (start a)).1.val
      rw [ktLiftTimeClamp_eq (show l ∈ Icc l u from ⟨le_rfl,hlu⟩),W.projection_readout]
      exact (hFp a l le_rfl).symm
    have hprod : (base (a,l),label a) = W.product (start a) := Prod.ext hb rfl
    change (W.product.symm (base (a,l),label a) : Phase) = F (a,l)
    rw [hprod,W.product.symm_apply_apply]
  have hGp (a : A) (r : I) : ktProjection (G (a,r)) = p (a,ktLiftTimeClamp l u r) := by
    change ktProjection (W.product.symm (base (a,r),label a)) = (base (a,r)).val
    rw [← W.projection_readout,W.product.apply_symm_apply]
  let G' (v : A×I) := if v.2 ≤ l then F v else G v
  have hG' : Continuous G' := hF.if_le hG continuous_snd continuous_const (by
    rintro ⟨a,r⟩ hr
    change r = l at hr
    subst r
    exact (hmatch a).symm)
  refine ⟨G',hG',?_,?_⟩
  · intro a
    change (if (0 : I) ≤ l then F (a,0) else G (a,0)) = _
    have hz : (0 : I) ≤ l := unitInterval.nonneg'
    rw [if_pos hz,hF0]
  · intro a r hr
    change ktProjection (if r ≤ l then F (a,r) else G (a,r)) = p (a,r)
    by_cases hs : r ≤ l
    · rw [if_pos hs]
      exact hFp a r hs
    · rw [if_neg hs,hGp,ktLiftTimeClamp_eq (show r ∈ Icc l u from ⟨le_of_not_ge hs,hr⟩)]

/-- A finite subdivision subordinate to actual windows produces a jointly
continuous lift starting from the literal initial edge. -/
theorem ktLiftThrough_of_subdivision {A : Type*} [TopologicalSpace A] (p : A × I → ActualKTQuotient)
    (hp : Continuous p) (z₀ : A → Phase) (hz₀ : Continuous z₀)
    (h₀ : ∀ a, ktProjection (z₀ a) = p (a,0))
    (t : ℕ → I) (N : ℕ) (ht₀ : t 0 = 0) (htN : t N = 1) (ht : Monotone t)
    (hsub : ∀ n < N, ∃ W : KTActualCoverWindow,
      ∀ a r, r ∈ Icc (t n) (t (n+1)) → p (a,r) ∈ W.region) :
    KTLiftThrough p z₀ 1 := by
  have step (n : ℕ) (hn : n ≤ N) : KTLiftThrough p z₀ (t n) := by
    induction n with
    | zero =>
      rw [ht₀]
      exact ktLiftThrough_zero p z₀ hz₀ h₀
    | succ n ih =>
      have hn' : n < N := Nat.lt_of_succ_le hn
      obtain ⟨W,hW⟩ := hsub n hn'
      exact ktLiftThrough_extend p hp z₀ (ht n.le_succ) (ih hn'.le) W hW
  rw [← htN]
  exact step N le_rfl

#print axioms ktLiftThrough_zero
#print axioms ktLiftThrough_extend
#print axioms ktLiftThrough_of_subdivision

end CannasHarness.Ch17ActualKodairaThurston
