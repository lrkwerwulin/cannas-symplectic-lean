import CannasHarness.Chapter28ActualFiniteRadiusBoxes

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualFiniteEvenSquaredRadius
open CannasHarness.Chapter28ActualClosedStripHadamard
open CannasHarness.Chapter28ActualEvenSquaredRadius
open CannasHarness.Chapter28ActualFiniteRadiusBoxes

variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Joint Banach-valued even-to-square theorem for an arbitrary
finite number of slots. The domain is exactly the same ordinary
parameter body times the complete nonnegative closed product of
squared radius intervals. It gives C∞ WITHIN this domain, not an
extension to negative squared radii. -/
theorem actualFinEvenSquareRead_smooth (n:ℕ) :
    ∀{P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (C:Set P) (r:ℝ),0<r→IsClosed C→Convex ℝ C→(interior C).Nonempty→
    ∀f:P×(Fin n→ℝ)→V,ContDiffOn ℝ ∞ f (actualFinSignedBox n C r)→
    (∀x∈actualFinSignedBox n C r,∀i:Fin n,f (actualFinFlip n i x)=f x)→
    ContDiffOn ℝ ∞ (actualFinEvenSquareRead n f) (actualFinSquaredBox n C r) := by
  induction n with
  | zero =>
    intro P _ _ C r hr hCl hCv hInt f hf hEven
    apply hf.congr_mono
    · intro x hx
      change f (actualFinRootRead 0 x)=f x
      exact congrArg f (Prod.ext rfl (funext fun i:Fin 0↦Fin.elim0 i))
    · intro x hx
      exact ⟨hx.1,(actualIntervalProduct_mem _ _ _).mpr (fun i:Fin 0↦Fin.elim0 i)⟩
  | succ n ih =>
    intro P _ _ C r hr hCl hCv hInt f hf hEven
    let C₁ := actualFinSignedBox n C r
    have hCl₁ : IsClosed C₁ := hCl.prod (actualIntervalProduct_closed (Fin n) (-r) r)
    have hCv₁ : Convex ℝ C₁ := hCv.prod (actualIntervalProduct_convex (Fin n) (-r) r)
    have hInt₁ : (interior C₁).Nonempty := by
      change (interior (C×ˢactualIntervalProduct (Fin n) (-r) r)).Nonempty
      rw [interior_prod_eq]
      exact hInt.prod (actualIntervalProduct_interior (Fin n) (-r) r (by linarith))
    let f₀ : (P×(Fin n→ℝ))×ℝ→V := f∘actualFinHeadJoin n
    have hf₀ : ContDiffOn ℝ ∞ f₀ (signedRadiusBox C₁ r) :=
      hf.comp (actualFinHeadJoin_smooth n).contDiffOn (actualFinHeadJoin_mapsTo n C r)
    have hEven₀ (x:(P×(Fin n→ℝ))×ℝ) (hx:x∈signedRadiusBox C₁ r) : f₀ (x.1,-x.2)=f₀ x := by
      have hF : actualFinFlip (n+1) 0 (actualFinHeadJoin n x)=actualFinHeadJoin n (x.1,-x.2) := by
        change (x.1.1,Function.update (Fin.cons (α:=fun _:Fin (n+1)↦ℝ) x.2 x.1.2) 0 (-(Fin.cons (α:=fun _:Fin (n+1)↦ℝ) x.2 x.1.2 0)))=
          (x.1.1,Fin.cons (α:=fun _:Fin (n+1)↦ℝ) (-x.2) x.1.2)
        rw [Fin.cons_zero,Fin.update_cons_zero]
      change f (actualFinHeadJoin n (x.1,-x.2))=f (actualFinHeadJoin n x)
      rw [←hF]
      exact hEven _ (actualFinHeadJoin_mapsTo n C r hx) 0
    let f₁ := actualEvenSquareRead f₀
    have hf₁ : ContDiffOn ℝ ∞ f₁ (squaredRadiusBox C₁ r) :=
      actualEvenSquareRead_smooth C₁ r hr hCl₁ hCv₁ hInt₁ f₀ hf₀ hEven₀
    let C₂ := squaredRadiusBox C r
    have hCl₂ : IsClosed C₂ := hCl.prod isClosed_Icc
    have hCv₂ : Convex ℝ C₂ := hCv.prod (convex_Icc _ _)
    have hInt₂ : (interior C₂).Nonempty := by
      rw [show C₂=C×ˢIcc (0:ℝ) (r^2) from rfl,interior_prod_eq,interior_Icc]
      exact hInt.prod (nonempty_Ioo.mpr (pow_pos hr 2))
    let f₂ : (P×ℝ)×(Fin n→ℝ)→V := f₁∘actualFinHeadShuffle n
    have hf₂ : ContDiffOn ℝ ∞ f₂ (actualFinSignedBox n C₂ r) :=
      hf₁.comp (actualFinHeadShuffle_smooth n).contDiffOn (actualFinHeadShuffle_mapsTo n C r)
    have hEven₂ (x:(P×ℝ)×(Fin n→ℝ)) (hx:x∈actualFinSignedBox n C₂ r) (i:Fin n) :
        f₂ (actualFinFlip n i x)=f₂ x := by
      let u := actualSquareRootRead (actualFinHeadShuffle n x)
      have hu : u∈signedRadiusBox C₁ r :=
        actualSquareRootRead_mapsTo C₁ r hr (actualFinHeadShuffle_mapsTo n C r hx)
      have hEq : actualFinHeadJoin n (actualSquareRootRead (actualFinHeadShuffle n (actualFinFlip n i x)))=
          actualFinFlip (n+1) i.succ (actualFinHeadJoin n u) := by
        change (x.1.1,Fin.cons (α:=fun _:Fin (n+1)↦ℝ) (Real.sqrt x.1.2) (Function.update x.2 i (-(x.2 i))))=
          (x.1.1,Function.update (Fin.cons (α:=fun _:Fin (n+1)↦ℝ) (Real.sqrt x.1.2) x.2) i.succ
            (-(Fin.cons (α:=fun _:Fin (n+1)↦ℝ) (Real.sqrt x.1.2) x.2 i.succ)))
        rw [Fin.cons_succ,Fin.cons_update]
      change f (actualFinHeadJoin n (actualSquareRootRead (actualFinHeadShuffle n (actualFinFlip n i x))))=
        f (actualFinHeadJoin n u)
      rw [hEq]
      exact hEven _ (actualFinHeadJoin_mapsTo n C r hu) i.succ
    have hh := ih C₂ r hr hCl₂ hCv₂ hInt₂ f₂ hf₂ hEven₂
    have hComp := hh.comp (actualFinHeadSplit_smooth n).contDiffOn (actualFinHeadSplit_mapsTo n C r)
    apply hComp.congr
    intro x hx
    change f (x.1,fun i↦Real.sqrt (x.2 i))=
      f (x.1,Fin.cons (α:=fun _:Fin (n+1)↦ℝ) (Real.sqrt (x.2 0)) (fun i↦Real.sqrt (x.2 i.succ)))
    apply congrArg f
    refine Prod.ext rfl (funext ?_)
    intro i
    change Real.sqrt (x.2 i)=Fin.cons (α:=fun _:Fin (n+1)↦ℝ)
      (Real.sqrt (x.2 0)) (fun j↦Real.sqrt (x.2 j.succ)) i
    refine Fin.cases ?_ (fun j↦?_) i
    · rw [Fin.cons_zero]
    · rw [Fin.cons_succ]

#print axioms actualFinEvenSquareRead_smooth
end CannasHarness.Chapter28ActualFiniteEvenSquaredRadius
