\\ Exact discriminant identities for the prime trace family.
check(ok, msg) = if(!ok, error(msg));
cheb(t, d) = {
  my(prev = 2, cur = t, next);
  for(i = 2, d, next = t*cur-prev; prev = cur; cur = next);
  return(cur);
};

run() = {
  my(count = 0);
  forprime(d = 7, 109,
    my(Q = cheb(x, d)-x-1, S = x^(2*d)-x^(d+1)-x^d-x^(d-1)+1);
    my(native = abs(poldisc(S)), main = d^(2*d));
    my(lucas = fibonacci(2*d-1)+fibonacci(2*d+1));
    check(Mod(1, d)*Q == Mod(1, d)*(x^d-x-1), "Artin-Schreier reduction");
    check(subst(Q, x, 1) == -1 && subst(Q, x, -3) == 2-lucas, "two endpoint values");
    check(subst(Q, x, 2)*subst(Q, x, -2) == 1, "reciprocal endpoints");
    check(x^d*subst(Q, x, x+1/x) == S, "trace lift");
    check(native == poldisc(Q)^2, "reciprocal discriminant");
    check(native == abs(polresultant(Q, (x^2-4)*deriv(Q)^2)), "paired derivative");
    main *= lucas-2;
    check(d*abs(native-main) < 2*main, "finite relative enclosure");
    check(native*6^(2*d) < (10*d)^(2*d), "defect exceeds six fifths");
    count++;
  );
  print(count, " prime degrees: exact derivative and discriminant identities, rational enclosures.");
};
run()
