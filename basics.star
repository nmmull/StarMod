{- HELPERS -}

DCL  TODO : Π A ∶ ⋆ → A

DCL  IMPLIES : Π _ ∶ ⋆ → Π _ ∶ ⋆ → ⋆
DEF  IMPLIES = λ A ∶ ⋆ ⇒ λ B ∶ ⋆ ⇒ Π _ ∶ A → B

DCL  PRED : Π _ ∶ ⋆ → ⋆
DEF  PRED = λ A ∶ ⋆ ⇒ Π _ ∶ A → ⋆

{- EQUALITY -}

DCL  eq : Π A ∶ ⋆ → Π x ∶ A → Π y ∶ A → ⋆
DCL  refl :
     Π A ∶ ⋆ →
     Π x ∶ A →
     eq A x x

DCL  rec_eq :
     Π A ∶ ⋆ →
     Π P ∶ PRED A →
     Π x ∶ A →
     Π y ∶ A →
     Π _ ∶ eq A x y →
     Π px ∶ P x →
     P y
DEF  rec_eq _ _ x x (refl _ x) px = px

DCL  sym :
     Π A ∶ ⋆ →
     Π x ∶ A →
     Π y ∶ A →
     Π _ ∶ eq A x y →
     eq A y x
PRF  sym =
     λ A ∶ ⋆ ⇒
     λ x ∶ A ⇒
     λ y ∶ A ⇒
     λ x_eq_y ∶ eq A x y ⇒
     rec_eq
       A
       (λ z ∶ A ⇒ eq A z x)
       x
       y
       x_eq_y
       (refl A x)

DCL  trans:
     Π A ∶ ⋆ →
     Π x ∶ A →
     Π y ∶ A →
     Π z ∶ A →
     Π _ ∶ eq A x y →
     Π _ ∶ eq A y z →
     eq A x z
PRF  trans =
     λ A ∶ ⋆ ⇒
     λ x ∶ A ⇒
     λ y ∶ A ⇒
     λ z ∶ A ⇒
     λ xy ∶ eq A x y ⇒
     λ yz ∶ eq A y z ⇒
     rec_eq
       A
       (λ q ∶ nat ⇒ eq A x q)
       y
       z
       yz
       xy

DCL  cong :
     Π A ∶ ⋆ →
     Π B ∶ ⋆ →
     Π f ∶ (Π _ ∶ A → B) →
     Π x ∶ A →
     Π y ∶ A →
     Π _ ∶ eq A x y →
     eq B (f x) (f y)
PRF  cong =
     λ A ∶ ⋆ ⇒
     λ B ∶ ⋆ ⇒
     λ f ∶ (Π _ ∶ A → B) ⇒
     λ x ∶ A ⇒
     λ y ∶ A ⇒
     λ x_eq_y ∶ eq A x y ⇒
     rec_eq
       A
       (λ z ∶ A ⇒ eq B (f x) (f z))
       x
       y
       x_eq_y
       (refl B (f x))

{- NATURAL NUMBERS -}

DCL  nat : ⋆
DCL  0 : nat
DCL  s : Π _ ∶ nat → nat

DCL  ind_nat :
     Π P ∶ PRED nat →
     Π base ∶ P 0 →
     Π step ∶ (Π n ∶ nat → IMPLIES (P n) (P (s n))) →
     Π n ∶ nat →
     P n
DEF  ind_nat P base step 0 = base
DEF  ind_nat P base step (s k) = step k (ind_nat P base step k)

DCL  add :
     Π x ∶ nat →
     Π y ∶ nat →
     nat
DEF  add 0 x = x
DEF  add (s k) x = s (add k x)

DCL  add_zero_right :
     Π n ∶ nat →
     eq nat (add n 0) n
PRF  add_zero_right =
     ind_nat
       {- TEST -}
       (λ m ∶ nat ⇒ eq nat (add m 0) m)
       {- BASE -}
       (refl nat 0)
       {- STEP -}
       (λ k ∶ nat ⇒
        λ pk ∶ eq nat (add k 0) k ⇒
        cong nat nat s (add k 0) k pk)

DCL  comm_lemma :
     Π m ∶ nat →
     Π n ∶ nat →
     eq nat (add (s m) n) (add m (s n))
PRF  comm_lemma =
     λ m ∶ nat ⇒
     λ n ∶ nat ⇒
     ind_nat
       (λ k ∶ nat ⇒ eq nat (add (s k) n) (add k (s n)))
       (refl nat (s n))
       (λ k ∶ nat ⇒
        λ pk ∶ eq nat (add (s k) n) (add k (s n)) ⇒
	cong nat nat s (add (s k) n) (add k (s n)) pk)
       m

DCL  add_comm :
     Π m ∶ nat →
     Π n ∶ nat →
     eq nat (add m n) (add n m)
PRF  add_comm =
     λ m ∶ nat ⇒
     ind_nat
       (λ k ∶ nat ⇒ eq nat (add m k) (add k m))
       (add_zero_right m)
       (λ k ∶ nat ⇒
        λ pk ∶ eq nat (add m k) (add k m) ⇒
	(trans nat (add m (s k)) (add (s m) k) (add (s k) m)
	  (sym nat (add (s m) k) (add m (s k)) (comm_lemma m k))
	  (cong nat nat s (add m k) (add k m) pk)))

{- BOOLEANS -}

DCL  bool : ⋆
DCL  tru : bool
DCL  fls : bool

{- LISTS -}

DCL  list : Π _ ∶ ⋆ → ⋆
DCL  nil : Π A ∶ ⋆ → list A
DCL  cons :
     Π A ∶ ⋆ →
     Π _ ∶ A →
     Π _ ∶ list A →
     list A

DCL  BASE_list :
     Π A ∶ ⋆ →
     Π _ ∶ PRED (list A) →
     ⋆
DEF  BASE_list =
     λ A ∶ ⋆ ⇒
     λ P ∶ PRED (list A) ⇒
     P (nil A)

DCL  STEP_list :
     Π A ∶ ⋆ →
     Π _ ∶ PRED (list A) →
     ⋆
DEF  STEP_list =
     λ A ∶ ⋆ ⇒
     λ P ∶ PRED (list A) ⇒
     Π x ∶ A →
     Π xs ∶ list A →
     Π _ ∶ P xs →
     P (cons A x xs)

DCL  ind_list :
     Π A ∶ ⋆ →
     Π l ∶ list A →
     Π P ∶ PRED (list A) →
     Π _ ∶ BASE_list A P →
     Π _ ∶ STEP_list A P →
     P l
DEF  ind_list A (nil A) _ base _ =
     base
DEF  ind_list A (cons A x xs) P base step =
     step x xs (ind_list A xs P base step)

DCL  is_empty :
     Π A ∶ ⋆ →
     Π _ ∶ list A →
     bool
DEF  is_empty _ (nil _) = tru
DEF  is_empty _ (cons _ _ _) = fls

DCL  nil_is_empty :
     Π A ∶ ⋆ →
     eq bool (is_empty A (nil A)) tru
PRF  nil_is_empty =
     λ A ∶ ⋆ ⇒
     refl bool tru

DCL  append :
     Π A ∶ ⋆ →
     Π _ ∶ list A →
     Π _ ∶ list A →
     list A
DEF  append _ (nil A) r = r
DEF  append A (cons A x xs) r = cons A x (append A xs r)

DCL  append_nil_right :
     Π A ∶ ⋆ →
     Π l ∶ list A →
     eq (list A) (append A l (nil A)) l
PRF  append_nil_right =
     λ A ∶ ⋆ ⇒
     λ l ∶ list A ⇒
     ind_list A l
       {- PREDICATE -}
       (λ r ∶ list A ⇒ eq (list A) (append A r (nil A)) r)
       {- BASE -}
       (refl (list A) (nil A))
       {- STEP -}
       (
         λ x ∶ A ⇒
         λ xs ∶ list A ⇒
	 λ ind_hyp ∶ eq (list A) (append A xs (nil A)) xs ⇒
	 (
	   cong
	   (list A)
	   (list A)
	   (cons A x)
	   (append A xs (nil A))
	   xs
	   ind_hyp
	 )
       )