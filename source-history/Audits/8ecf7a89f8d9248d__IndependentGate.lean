import CannasHarness.Chapter05BilliardPolygonComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
open scoped ContDiff BigOperators RealInnerProductSpace
namespace CannasBilliardRaw
open CannasHarness.Smooth
open Ch05NativePlaneReflection Ch05NativeConvexFlight Ch05NativePerimeterCritical Ch05BilliardPolygonComplete

theorem raw_core_exact {ι:Type*} [Fintype ι]
    (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K) (succ:Equiv.Perm ι)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (x:ι→ℝ) (t:ι→ℂ)
    (hd:∀ i,HasDerivAt χ (t i) (x i)) (ht:∀ i,‖t i‖=1)
    (hb:∀ i,χ (x i)∈frontier K) (hn:∀ i,χ (x i)≠χ (x (succ i))) :
    fderiv ℝ (ch05NegativePerimeter succ χ) x=0 ↔
      NativeBilliardPolygon K succ (fun i => χ (x i)) t :=
  critical_iff_genuine_billiard_polygon K hK hs succ χ hχ x t hd ht hb hn

theorem raw_book_exact (N:ℕ) (hN:1<N)
    (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hp:Function.Periodic χ 1)
    (hb:range χ=frontier K) (hu:∀ s:ℝ,‖deriv χ s‖=1)
    (x:Fin N→ℝ) (hn:∀ i,χ (x i)≠χ (x (finRotate N i))) :
    fderiv ℝ (ch05NegativePerimeter (finRotate N) χ) x=0 ↔
      NativeBilliardPolygon K (finRotate N) (fun i => χ (x i)) (fun i => deriv χ (x i)) :=
  book_cyclic_polygon_criterion N hN K hK hs χ hχ hp hb hu x hn

theorem raw_reflection_constructed {ι:Type*} [Fintype ι]
    (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K) (succ:Equiv.Perm ι)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (x:ι→ℝ) (t:ι→ℂ)
    (hd:∀ i,HasDerivAt χ (t i) (x i)) (ht:∀ i,‖t i‖=1)
    (hb:∀ i,χ (x i)∈frontier K) (hn:∀ i,χ (x i)≠χ (x (succ i)))
    (hc:fderiv ℝ (ch05NegativePerimeter succ χ) x=0) :
    ∀ i,unitDirection (χ (x i)) (χ (x (succ i)))=
      tangentReflection (t i) (unitDirection (χ (x (succ.symm i))) (χ (x i))) := by
  have hp:=(critical_iff_genuine_billiard_polygon K hK hs succ χ hχ x t hd ht hb hn).1 hc
  exact hp.reflection

theorem raw_unit_free_flight {ι:Type*} [Fintype ι]
    (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K) (succ:Equiv.Perm ι)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (x:ι→ℝ) (t:ι→ℂ)
    (hd:∀ i,HasDerivAt χ (t i) (x i)) (ht:∀ i,‖t i‖=1)
    (hb:∀ i,χ (x i)∈frontier K) (hn:∀ i,χ (x i)≠χ (x (succ i)))
    (hc:fderiv ℝ (ch05NegativePerimeter succ χ) x=0) :
    ∀ i,‖unitDirection (χ (x i)) (χ (x (succ i)))‖=1 ∧
      ∀ τ:ℝ,HasDerivAt (unitFlight (χ (x i)) (χ (x (succ i))))
        (unitDirection (χ (x i)) (χ (x (succ i)))) τ := by
  have hp:=(critical_iff_genuine_billiard_polygon K hK hs succ χ hχ x t hd ht hb hn).1 hc
  exact fun i => ⟨hp.unit_speed i,hp.free_derivative i⟩

theorem raw_physical_endpoints {ι:Type*} [Fintype ι]
    (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K) (succ:Equiv.Perm ι)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (x:ι→ℝ) (t:ι→ℂ)
    (hd:∀ i,HasDerivAt χ (t i) (x i)) (ht:∀ i,‖t i‖=1)
    (hb:∀ i,χ (x i)∈frontier K) (hn:∀ i,χ (x i)≠χ (x (succ i)))
    (hc:fderiv ℝ (ch05NegativePerimeter succ χ) x=0) :
    ∀ i,0<‖χ (x (succ i))-χ (x i)‖ ∧
      unitFlight (χ (x i)) (χ (x (succ i))) 0=χ (x i) ∧
      unitFlight (χ (x i)) (χ (x (succ i))) ‖χ (x (succ i))-χ (x i)‖=χ (x (succ i)) := by
  have hp:=(critical_iff_genuine_billiard_polygon K hK hs succ χ hχ x t hd ht hb hn).1 hc
  exact fun i => ⟨hp.duration_pos i,hp.flight_start i,hp.flight_finish i⟩

theorem raw_first_collision {ι:Type*} [Fintype ι]
    (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K) (succ:Equiv.Perm ι)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (x:ι→ℝ) (t:ι→ℂ)
    (hd:∀ i,HasDerivAt χ (t i) (x i)) (ht:∀ i,‖t i‖=1)
    (hb:∀ i,χ (x i)∈frontier K) (hn:∀ i,χ (x i)≠χ (x (succ i)))
    (hc:fderiv ℝ (ch05NegativePerimeter succ χ) x=0) :
    ∀ i τ,τ∈Icc 0 ‖χ (x (succ i))-χ (x i)‖→
      (unitFlight (χ (x i)) (χ (x (succ i))) τ∈frontier K ↔ τ=0 ∨ τ=‖χ (x (succ i))-χ (x i)‖) := by
  have hp:=(critical_iff_genuine_billiard_polygon K hK hs succ χ hχ x t hd ht hb hn).1 hc
  exact hp.first_collision

theorem raw_nongrazing {ι:Type*} [Fintype ι]
    (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K) (succ:Equiv.Perm ι)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (x:ι→ℝ) (t:ι→ℂ)
    (hd:∀ i,HasDerivAt χ (t i) (x i)) (ht:∀ i,‖t i‖=1)
    (hb:∀ i,χ (x i)∈frontier K) (hn:∀ i,χ (x i)≠χ (x (succ i)))
    (hc:fderiv ℝ (ch05NegativePerimeter succ χ) x=0) :
    ∀ i,(-1:ℝ) < inner ℝ (unitDirection (χ (x i)) (χ (x (succ i)))) (t i) ∧
      inner ℝ (unitDirection (χ (x i)) (χ (x (succ i)))) (t i) < 1 := by
  have hp:=(critical_iff_genuine_billiard_polygon K hK hs succ χ hχ x t hd ht hb hn).1 hc
  exact hp.nongrazing

theorem raw_native_frechet_critical_match {ι:Type*} [Fintype ι]
    (succ:Equiv.Perm ι) (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (x:ι→ℝ) (t:ι→ℂ)
    (hd:∀ i,HasDerivAt χ (t i) (x i)) (hn:∀ i,χ (x i)≠χ (x (succ i))) :
    fderiv ℝ (ch05NegativePerimeter succ χ) x=0 ↔
      ∀ i,inner ℝ (unitDirection (χ (x (succ.symm i))) (χ (x i))) (t i)=
        inner ℝ (unitDirection (χ (x i)) (χ (x (succ i)))) (t i) :=
  negative_perimeter_critical_iff_matching succ χ hχ x t hd hn

theorem raw_no_straight_branch (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (a b c:ℂ) (ha:a∈frontier K) (hb:b∈frontier K) (hc:c∈frontier K)
    (hab:a≠b) (hbc:b≠c) : unitDirection a b≠unitDirection b c :=
  strict_convex_no_straight K hK hs a b c ha hb hc hab hbc

theorem raw_plane_two_possibilities (t a b:ℂ) (ht:‖t‖=1) (ha:‖a‖=1) (hb:‖b‖=1)
    (hp:inner ℝ a t=inner ℝ b t) : b=a ∨ b=tangentReflection t a :=
  unit_projection_dichotomy t a b ht ha hb hp

theorem raw_negative_sign_exact {ι:Type*} [Fintype ι] (succ:Equiv.Perm ι)
    (χ:ℝ→ℂ) (x:ι→ℝ) :
    ch05NegativePerimeter succ χ x= -(∑ i,‖χ (x i)-χ (x (succ i))‖) := by
  simp only [ch05NegativePerimeter,ch05NegativeChord,Finset.sum_neg_distrib]

theorem raw_two_bounce_book
    (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hp:Function.Periodic χ 1)
    (hb:range χ=frontier K) (hu:∀ s:ℝ,‖deriv χ s‖=1)
    (x:Fin 2→ℝ) (hn:∀ i,χ (x i)≠χ (x (finRotate 2 i))) :
    fderiv ℝ (ch05NegativePerimeter (finRotate 2) χ) x=0 ↔
      NativeBilliardPolygon K (finRotate 2) (fun i => χ (x i)) (fun i => deriv χ (x i)) :=
  book_cyclic_polygon_criterion 2 (by decide) K hK hs χ hχ hp hb hu x hn

theorem raw_contDiff_actual_perimeter {ι:Type*} [Fintype ι]
    (succ:Equiv.Perm ι) (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (x:ι→ℝ)
    (hn:∀ i,χ (x i)≠χ (x (succ i))) :
    ContDiffAt ℝ ∞ (ch05NegativePerimeter succ χ) x :=
  negative_perimeter_contDiffAt succ χ hχ x hn

#print axioms raw_core_exact
#print axioms raw_book_exact
#print axioms raw_reflection_constructed
#print axioms raw_unit_free_flight
#print axioms raw_physical_endpoints
#print axioms raw_first_collision
#print axioms raw_nongrazing
#print axioms raw_native_frechet_critical_match
#print axioms raw_no_straight_branch
#print axioms raw_plane_two_possibilities
#print axioms raw_negative_sign_exact
#print axioms raw_two_bounce_book
#print axioms raw_contDiff_actual_perimeter
end CannasBilliardRaw
