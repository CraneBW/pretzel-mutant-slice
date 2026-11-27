import Std

namespace Pretzel
open Lean.Grind

/- The star relations after taking coordinates over the character field. -/
section Star
variable {F : Type} [CommRing F]

theorem starCenter (h w : F) (leg : (0 : F) * w + h = 0) : h = 0 := by
  simpa only [Semiring.zero_mul, AddCommMonoid.zero_add] using leg

theorem starUnit (u v w : F) (inv : v*u = 1) (leg : u*w = 0) : w = 0 := by
  calc
    w = (v*u)*w := by rw [inv, Semiring.one_mul]
    _ = v*(u*w) := Semiring.mul_assoc ..
    _ = 0 := by rw [leg, Semiring.mul_zero]

def total : List F → F
  | [] => 0
  | x :: xs => x + total xs

theorem starFree (xs : List F) (y : F) : total (y :: xs) = 0 ↔ y = -(total xs) := by
  change y + total xs = 0 ↔ _
  constructor
  · intro h
    calc
      y = y + (total xs + -(total xs)) := by rw [AddCommGroup.add_neg_cancel, Semiring.add_zero]
      _ = (y + total xs) + -(total xs) := (Semiring.add_assoc ..).symm
      _ = -(total xs) := by rw [h, AddCommMonoid.zero_add]
  · intro h
    rw [h, Ring.neg_add_cancel]

/-- On s active legs, the first coordinate is determined by the other s-1. -/
theorem starCoordinates (xs : List F) : ∃ y : F, total (y :: xs) = 0 ∧
    ∀ z, total (z :: xs) = 0 → z = y :=
  ⟨-total xs, (starFree xs _).2 rfl, fun _ h => (starFree xs _).1 h⟩
end Star

/- Constructive lifting of a generator of G/qG through a bounded q-group. -/
section Lift
variable {G : Type} (act : Nat → G → G) (add : G → G → G) (zero g : G)
variable (dist : ∀ a x y, act a (add x y) = add (act a x) (act a y))
variable (comp : ∀ a b x, act a (act b x) = act (a*b) x)
variable (join : ∀ a b, add (act a g) (act b g) = act (a+b) g)

include dist comp join in
theorem cyclicLift (q k : Nat) (one : ∀ x, act 1 x = x)
    (killed : ∀ x, act (q^k) x = zero)
    (digit : ∀ x, ∃ d y, x = add (act d g) (act q y)) :
    ∀ x, ∃ n, x = act n g := by
  have step : ∀ j, ∀ x, ∃ n, act (q^j) x = act n g := by
    have descend : ∀ i j, i+j=k → ∀ x, ∃ n, act (q^j) x = act n g := by
      intro i
      induction i with
      | zero =>
        intro j hj x
        have e : j = k := by omega
        exact ⟨q^k, by rw [e, killed, killed]⟩
      | succ i ih =>
        intro j hj x
        obtain ⟨d, y, rep⟩ := digit x
        obtain ⟨n, hn⟩ := ih (j+1) (by omega) y
        refine ⟨q^j*d+n, ?_⟩
        rw [rep, dist, comp, comp, ← Nat.pow_succ, hn, join]
    intro j x
    by_cases h : j ≤ k
    · exact descend (k-j) j (by omega) x
    · have hj : j = (j-k)+k := by omega
      refine ⟨q^j, ?_⟩
      rw [hj, Nat.pow_add, ← comp, ← comp, killed, killed]
  intro x
  obtain ⟨n, hn⟩ := step 0 x
  exact ⟨n, by simpa only [Nat.pow_zero, one] using hn⟩
end Lift

/-- A self-linking with reduced denominator q² cannot be cancelled by a term
    with denominator q.  Apply after splitting the long cyclic summand. -/
theorem linkingDenominator (q u v : Int) (unit : ¬ q ∣ u) :
    ¬ q*q ∣ u+q*v := by
  intro h
  have sum := Int.dvd_trans (Int.dvd_mul_right q q) h
  have diff := Int.dvd_sub sum (Int.dvd_mul_right q v)
  exact unit (by simpa only [Int.add_sub_cancel] using diff)

/- Two-strand Artin move in any group, with the group axioms as parameters. -/
section Braid
variable {G : Type} (mul : G → G → G) (inv : G → G)
def conjug (x y : G) := mul (mul x y) (inv x)
def braid (p : G × G) := (conjug mul inv p.1 p.2, p.1)
variable (cancel : ∀ a b, mul (mul a (inv b)) b = a)
variable (conjMul : ∀ a b c, conjug mul inv a (conjug mul inv b c) =
    conjug mul inv (mul a b) c)
variable (self : ∀ a, conjug mul inv a a = a)

include cancel in
theorem braidProduct (a b : G) :
    mul (braid mul inv (a,b)).1 (braid mul inv (a,b)).2 = mul a b := by
  exact cancel (mul a b) a

include cancel conjMul self in
theorem braidSquared (a b : G) : braid mul inv (braid mul inv (a,b)) =
    (conjug mul inv (mul a b) a, conjug mul inv (mul a b) b) := by
  apply Prod.ext
  · change conjug mul inv (conjug mul inv a b) a = _
    conv => lhs; arg 4; rw [← self a]
    rw [conjMul, show mul (conjug mul inv a b) a = mul a b from cancel (mul a b) a]
  · change conjug mul inv a b = conjug mul inv (mul a b) b
    rw [← conjMul a b b, self b]
def twiceIter (n : Nat) (p : G × G) : G × G :=
  match n with
  | 0 => p
  | j+1 => braid mul inv (braid mul inv (twiceIter j p))

def byConjug (u : G) (n : Nat) (a : G) : G :=
  match n with
  | 0 => a
  | j+1 => conjug mul inv u (byConjug u j a)

include cancel conjMul self in
theorem boxPower (n : Nat) (a b : G) :
    twiceIter mul inv n (a,b) =
      (byConjug mul inv (mul a b) n a, byConjug mul inv (mul a b) n b) ∧
    mul (twiceIter mul inv n (a,b)).1 (twiceIter mul inv n (a,b)).2 = mul a b := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    let p := twiceIter mul inv j (a,b)
    have hp : mul p.1 p.2 = mul a b := ih.2
    constructor
    · change braid mul inv (braid mul inv (p.1,p.2)) = _
      rw [braidSquared mul inv cancel conjMul self, hp]
      change (conjug mul inv (mul a b) (twiceIter mul inv j (a,b)).1,
        conjug mul inv (mul a b) (twiceIter mul inv j (a,b)).2) = _
      rw [ih.1]
      rfl
    · change mul (braid mul inv (braid mul inv p)).1 (braid mul inv (braid mul inv p)).2 = _
      exact (braidProduct mul inv cancel _ _).trans ((braidProduct mul inv cancel p.1 p.2).trans hp)
end Braid

section Matrix
variable {F : Type} [CommRing F]
structure Mat (F : Type) where
  aa : F
  ab : F
  ba : F
  bb : F
  deriving DecidableEq

def mm (x y : Mat F) : Mat F :=
  ⟨x.aa*y.aa+x.ab*y.ba, x.aa*y.ab+x.ab*y.bb,
   x.ba*y.aa+x.bb*y.ba, x.ba*y.ab+x.bb*y.bb⟩
def scalar (t : F) : Mat F := ⟨t,0,0,t⟩
def meridian (t z iz : F) : Mat F := ⟨0,z,t*iz,0⟩

theorem meridianSquare (t z iz : F) (h : z*iz=1) :
    mm (meridian t z iz) (meridian t z iz) = scalar t := by
  have h₁ : z*(t*iz) = t := by
    calc
      _ = t*(z*iz) := by rw [← Semiring.mul_assoc, CommSemiring.mul_comm z t, Semiring.mul_assoc]
      _ = _ := by rw [h, Semiring.mul_one]
  have h₂ : t*iz*z = t := by rw [CommSemiring.mul_comm (t*iz) z, h₁]
  simp only [mm, meridian, scalar, Semiring.zero_mul, Semiring.mul_zero,
    AddCommMonoid.zero_add, Semiring.add_zero, h₁, h₂]

/- The Fox numerator times (1-U) factors using U^(k+1)=L U^k L.
    This argument works in a noncommutative matrix ring. -/
end Matrix
section Fox
variable {R : Type} [Ring R]
def geometric (u : R) : Nat → R
  | 0 => 0
  | k+1 => geometric u k + u^k

theorem geometricClosed (u : R) (k : Nat) : geometric u k * (1-u) = 1-u^k := by
  induction k with
  | zero => simp only [geometric, Semiring.zero_mul, Semiring.pow_zero, AddCommGroup.sub_self]
  | succ k ih =>
    rw [geometric, Semiring.right_distrib, ih, Semiring.pow_succ, Ring.sub_eq_add_neg 1 u,
      Semiring.left_distrib, Semiring.mul_one, Ring.mul_neg, ← Semiring.add_assoc,
      AddCommGroup.sub_add_cancel, Ring.sub_eq_add_neg]

theorem foxFactor (l v w : R) (closure : l*v*l=w) :
    (1-l)*(1-v)+v-w=(1+l*v)*(1-l) := by
  simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
    Semiring.mul_one, Semiring.one_mul, Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg, AddCommGroup.neg_add, closure]
  calc
    _ = (-v + v) + ((1 + l*v) + (-l + -w)) := by
      simp only [Semiring.add_assoc, Semiring.add_comm, AddCommMonoid.add_left_comm]
    _ = _ := by rw [Ring.neg_add_cancel, AddCommMonoid.zero_add]
end Fox

/- Sign of a real centered unit-circle norm: a common scalar times squares. -/
theorem signObstruction {R : Type} [Mul R] [LE R] [LT R] [OfNat R 0]
    (nonneg : ∀ {a b : R}, 0 ≤ a → 0 ≤ b → 0 ≤ a*b)
    (nonpos : ∀ {a b : R}, a ≤ 0 → 0 ≤ b → a*b ≤ 0)
    (split : ∀ a : R, 0 ≤ a ∨ a ≤ 0) (disjoint : ∀ {a b : R}, a < b → ¬ b ≤ a)
    {x y : R} (hx : 0 < x) (hy : y < 0) :
    ¬ ∃ s a b : R, 0 ≤ a ∧ 0 ≤ b ∧ x=s*a ∧ y=s*b := by
  rintro ⟨s,a,b,ha,hb,rfl,rfl⟩
  cases split s with
  | inl hs => exact disjoint hy (nonneg hs hb)
  | inr hs => exact disjoint hx (nonpos hs ha)

/- Clearing denominators in the determinant of two rank-one projections.
   The variables and identities work over any commutative coefficient ring. -/
section Residue
variable {F : Type} [CommRing F]
theorem detMulBalanced (a b : Mat F) :
    (mm a b).aa*(mm a b).bb + ((a.aa*a.bb)*(b.ab*b.ba)+(a.ab*a.ba)*(b.aa*b.bb)) =
    (mm a b).ab*(mm a b).ba + ((a.aa*a.bb)*(b.aa*b.bb)+(a.ab*a.ba)*(b.ab*b.ba)) := by
  simp only [mm, Semiring.left_distrib,
    CommSemiring.mul_comm, CommSemiring.mul_left_comm, Semiring.add_assoc,
    Semiring.add_comm, AddCommMonoid.add_left_comm]

def det2 (x : Mat F) := x.aa*x.bb-x.ab*x.ba

theorem balance (a b c d : F) (h : a+d=c+b) : a-b=c-d := by
  apply AddCommGroup.sub_eq_iff.mpr
  calc
    a = (a+d)+ -d := by rw [Semiring.add_assoc, AddCommGroup.add_neg_cancel, Semiring.add_zero]
    _ = (c+b)+ -d := by rw [h]
    _ = (c-d)+b := by
      simp only [Ring.sub_eq_add_neg, Semiring.add_assoc, Semiring.add_comm]

theorem diffProduct (a b c d : F) : (a-b)*(c-d) = (a*c+b*d)-(a*d+b*c) := by
  simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
    Ring.mul_neg, Ring.neg_mul, AddCommGroup.neg_add, AddCommGroup.neg_neg,
    Semiring.add_assoc, Semiring.add_comm, AddCommMonoid.add_left_comm]

theorem detProduct (a b : Mat F) : det2 (mm a b) = det2 a * det2 b := by
  unfold det2
  rw [diffProduct]
  exact balance _ _ _ _ ((detMulBalanced a b).trans (Semiring.add_comm ..))

/-- In the residue at the largest box these two columns are the two image lines.
    For conjugate row parameters the last two factors form an absolute square. -/
theorem residueDifference (a b x y cx cy : F) :
    det2 (mm (mm (⟨x,y,1,1⟩ : Mat F) ⟨a,0,0,-b⟩) ⟨cx,1,cy,1⟩) =
      -(a*b)*((x-y)*(cx-cy)) := by
  rw [detProduct, detProduct]
  simp only [det2, Semiring.mul_one, Semiring.zero_mul,
    Ring.sub_eq_add_neg, AddCommGroup.neg_zero, Semiring.add_zero, Ring.mul_neg,
    Semiring.mul_assoc, CommSemiring.mul_comm]

theorem detUpdate (x : Mat F) (s : F) :
    det2 ⟨1+s*x.aa,s*x.ab,s*x.ba,1+s*x.bb⟩ =
    1+s*(x.aa+x.bb)+s*s*det2 x := by
  simp only [det2, Ring.sub_eq_add_neg, Semiring.left_distrib,
    Semiring.mul_one, Ring.mul_neg,
    CommSemiring.mul_comm, CommSemiring.mul_left_comm,
    Semiring.add_assoc, Semiring.add_comm, AddCommMonoid.add_left_comm]

def exchange (z iz : F) : Mat F := ⟨0,z-1,iz-1,0⟩
def evenBox (c y : F) : Mat F := ⟨c*(1+1),-(c*y),-(c*y),c*(1+1)⟩
def defect (z iz : F) := (1-z)+(1-iz)

theorem exchangeProduct (z iz : F) (h : z*iz=1) : (z-1)*(iz-1) = defect z iz := by
  rw [diffProduct, h]
  simp only [defect, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg,
    AddCommGroup.neg_add, Semiring.add_assoc, Semiring.add_comm, AddCommMonoid.add_left_comm]

theorem exchangeDet (z iz : F) (h : z*iz=1) : det2 (exchange z iz) = -defect z iz := by
  change 0*0-(z-1)*(iz-1) = _
  rw [exchangeProduct z iz h, Semiring.zero_mul, Ring.sub_eq_add_neg, AddCommMonoid.zero_add]

theorem evenTrace (c y z iz : F) :
    (mm (evenBox c y) (exchange z iz)).aa + (mm (evenBox c y) (exchange z iz)).bb =
    c*y*defect z iz := by
  simp only [mm, evenBox, exchange, defect, Semiring.mul_zero,
    Semiring.add_zero, Ring.sub_eq_add_neg, Semiring.left_distrib, Ring.neg_mul,
    Ring.mul_neg, Semiring.mul_one, AddCommGroup.neg_add, AddCommGroup.neg_neg,
    Semiring.add_assoc, Semiring.add_comm, AddCommMonoid.add_left_comm]

/-- Single-pair second-order term and linear term in the closed formula. -/
theorem singleUpdate (c y z iz s : F) (h : z*iz=1) :
    let j := evenBox c y
    let x := mm j (exchange z iz)
    det2 ⟨1+s*x.aa,s*x.ab,s*x.ba,1+s*x.bb⟩ =
      1+s*(c*y*defect z iz)+s*s*(det2 j*(-defect z iz)) := by
  dsimp only
  rw [detUpdate, evenTrace, detProduct, exchangeDet _ _ h]

/-- Clearing the simple pole denominators of 1 + linear*S - quadratic*S².
    At a simple pole the surviving numerator has the opposite sign. -/
theorem poleNumerator (b c n d : F) (hd : d=0) :
    d*d + b*n*d - c*n*n = -(c*n*n) := by
  simp only [hd, Semiring.mul_zero, Semiring.add_zero, Ring.sub_eq_add_neg,
    AddCommMonoid.zero_add]

theorem centerNumerator (b c n d : F) (hn : n=0) :
    d*d + b*n*d - c*n*n = d*d := by
  simp only [hn, Semiring.mul_zero, Semiring.zero_mul, Semiring.add_zero,
    Ring.sub_eq_add_neg, AddCommGroup.neg_zero]

theorem oneSubNonzero (x : F) (hx : x ≠ 1) : 1-x ≠ 0 := by
  intro h
  have eq := AddCommGroup.sub_eq_iff.mp h
  rw [AddCommMonoid.zero_add] at eq
  exact hx eq.symm

/-- At a primitive (2k+1)-st root the two numerator factors of R_(2k+1)
    survive, and every contribution with smaller pole order is killed. -/
theorem largestPole (t s other rest : F) (k : Nat) (hk : 0 < k)
    (order : t^(2*k+1)=1)
    (primitive : ∀ j : Nat, 0 < j → j < 2*k+1 → t^j ≠ 1)
    (domain : ∀ {a b : F}, a ≠ 0 → b ≠ 0 → a*b ≠ 0)
    (hs : s ≠ 0) (ho : other ≠ 0) :
    s*(1-t^k)*(1-t^(k+1))*other + (1-t^(2*k+1))*rest ≠ 0 := by
  rw [order, show (1:F)-1=0 by rw [Ring.sub_eq_add_neg, AddCommGroup.add_neg_cancel],
    Semiring.zero_mul, Semiring.add_zero]
  exact domain (domain (domain hs (oneSubNonzero _ (primitive k hk (by omega))))
    (oneSubNonzero _ (primitive (k+1) (by omega) (by omega)))) ho

theorem evenPowerRoot (t : F) (h : t*t=1) (k : Nat) : t^(2*k)=1 := by
  induction k with
  | zero => exact Semiring.pow_zero _
  | succ k ih =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega, Semiring.pow_succ, Semiring.pow_succ, ih,
      Semiring.one_mul, h]

theorem centerVanishing (t : F) (h : t*t=1) (k : Nat) :
    (1-t^k)*(1-t^(k+1))=0 := by
  by_cases hk : k%2=0
  · have hp : t^k=1 := by
      conv => lhs; arg 2; rw [show k=2*(k/2) by omega]
      exact evenPowerRoot t h _
    rw [hp, Ring.sub_eq_add_neg, AddCommGroup.add_neg_cancel, Semiring.zero_mul]
  · have hp : t^(k+1)=1 := by
      rw [show k+1=2*((k+1)/2) by omega, evenPowerRoot t h]
    rw [hp, show (1:F)-1=0 by rw [Ring.sub_eq_add_neg, AddCommGroup.add_neg_cancel],
      Semiring.mul_zero]

end Residue

/- Projective plane argument in the shared-prime branch.  A normal represents
   the first three coordinates of a linear form on the sum-zero 4-space. -/
namespace Planes
abbrev Pt := Nat × Nat × Nat
def points (q : Nat) : List Pt :=
  ((List.range q).flatMap fun b => (List.range q).map fun c => (1,b,c)) ++
    ((List.range q).map fun c => (0,1,c)) ++ [(0,0,1)]
def dot (q : Nat) (v w : Pt) :=
  (v.1*w.1 + v.2.1*w.2.1 + v.2.2*w.2.2) % q
def evenSupport (q : Nat) (v : Pt) : Bool :=
  let (a,b,c) := v
  ([a,b,c,(q-(a+b+c)%q)%q].filter (· != 0)).length % 2 == 0

def covers (q : Nat) :=
  (points q).all fun u => (points q).all fun h =>
    decide (u = h) || (points q).any fun v =>
      decide (dot q u v = 0) && decide (dot q h v ≠ 0) && evenSupport q v

set_option maxRecDepth 4000 in
theorem allThree : covers 3 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem allFive : covers 5 = true := by decide

theorem planeWitness (q : Nat) (hc : covers q = true) (u h : Pt)
    (hu : u ∈ points q) (hh : h ∈ points q) (ne : u ≠ h) :
    ∃ v ∈ points q, dot q u v = 0 ∧ dot q h v ≠ 0 ∧ evenSupport q v = true := by
  have outer := List.all_eq_true.mp hc u hu
  have inner := List.all_eq_true.mp outer h hh
  rcases Bool.or_eq_true_iff.mp inner with same | hits
  · exact False.elim (ne (of_decide_eq_true same))
  · obtain ⟨v,hv,hp⟩ := List.any_eq_true.mp hits
    obtain ⟨p₁,ev⟩ := Bool.and_eq_true_iff.mp hp
    obtain ⟨eq,neq⟩ := Bool.and_eq_true_iff.mp p₁
    exact ⟨v,hv,of_decide_eq_true eq,of_decide_eq_true neq,ev⟩
end Planes
end Pretzel
